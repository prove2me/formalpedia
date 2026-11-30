-- Prove2me | solution 1 for Hlawka310.small_row_band_2_packet_2_3
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-30T07:59:11.898615+00:00
-- url     : https://prove2.me/submissions/cd5b4715-54a4-4387-8e0f-53ede7fbb685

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

def smallRowParametersB2T2Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(78/25:ℚ), (313/100:ℚ)⟩ : RatInterval),⟨![(927505853/1070728000:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)],![(3150337181/3212184000:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(5316032273129/8000000000000:ℚ),(4358784273129/8000000000000:ℚ),(23669/125000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (98927592611,101094864832), powerIntervalFromScaled (559686231/4282912000:ℚ) (131074332492,133769036814)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (263379335741044931/500000000000000000:ℚ) (3893108027391,3898638419910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (440539807952,447045188525)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (258324592499444931/500000000000000000:ℚ) (3783647982970,3789185488117)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (98927592611,101094864832), powerIntervalFromScaled (232871063/1606092000:ℚ) (163555471513,166744541675)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (263379335741044931/500000000000000000:ℚ) (3893108027391,3898638419910)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199)⟩ ![
    ⟨⟨powerIntervalFromScaled (559686231/4282912000:ℚ) (131074332492,133769036814), powerIntervalFromScaled (6508454567/25697472000:ℚ) (536588454499,544008203990)⟩,⟨powerIntervalFromScaled (115121994694076279/250000000000000000:ℚ) (3194177186250,3199667291609), powerIntervalFromScaled (700187891610242599/1000000000000000000:ℚ) (5918376823895,5923049914949)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (440539807952,447045188525), powerIntervalFromScaled (296642737/856582400:ℚ) (1044863455732,1056002373176)⟩,⟨powerIntervalFromScaled (102322140464426279/250000000000000000:ℚ) (2685497212292,2690815271572), powerIntervalFromScaled (669241344064242599/1000000000000000000:ℚ) (5537458456248,5542385577505)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/1606092000:ℚ) (163555471513,166744541675), powerIntervalFromScaled (882523/3212184:ℚ) (638133532686,646431201319)⟩,⟨powerIntervalFromScaled (112561419760851279/250000000000000000:ℚ) (3090169928592,3095635465501), powerIntervalFromScaled (696939777708142599/1000000000000000000:ℚ) (5878015798027,5882717594417)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199), powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576)⟩ ![
    ⟨⟨powerIntervalFromScaled (6508454567/25697472000:ℚ) (536588454499,544008203990), powerIntervalFromScaled (1077816421/3426329600:ℚ) (851401382810,861305448729)⟩,⟨powerIntervalFromScaled (625212525734550969/1000000000000000000:ℚ) (5009729850178,5014943137495), powerIntervalFromScaled (742937611468897619/1000000000000000000:ℚ) (6457743782228,6461994615290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (1044863455732,1056002373176), powerIntervalFromScaled (2076499159/5139494400:ℚ) (1450962545296,1464171969053)⟩,⟨powerIntervalFromScaled (564925873702150969/1000000000000000000:ℚ) (4315253449436,4320714142926), powerIntervalFromScaled (692110111345597619/1000000000000000000:ℚ) (5818166356504,5822909950674)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/3212184:ℚ) (638133532686,646431201319), powerIntervalFromScaled (1090913437/3212184000:ℚ) (1002324710064,1013207832219)⟩,⟨powerIntervalFromScaled (610022287385550969/1000000000000000000:ℚ) (4831630067484,4836921474761), powerIntervalFromScaled (732783103650197619/1000000000000000000:ℚ) (6328264457369,6332623058334)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (1077816421/3426329600:ℚ) (851401382810,861305448729), powerIntervalFromScaled (2414697937/6424368000:ℚ) (1243996085809,1256228638431)⟩,⟨powerIntervalFromScaled (1306763884163463/1953125000000000:ℚ) (5535288189740,5540216647922), powerIntervalFromScaled (196230053672967783/250000000000000000:ℚ) (7001883932352,7005640074267)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/5139494400:ℚ) (1450962545296,1464171969053), powerIntervalFromScaled (296642737/642436800:ℚ) (1928319747990,1943278365975)⟩,⟨powerIntervalFromScaled (2345148968505051/3906250000000000:ℚ) (4719402350354,4724737934640), powerIntervalFromScaled (181241024610817783/250000000000000000:ℚ) (6229139496652,6233577913280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/3212184000:ℚ) (1002324710064,1013207832219), powerIntervalFromScaled (649651937/1606092000:ℚ) (1454517594598,1467742520344)⟩,⟨powerIntervalFromScaled (20247241265637283/31250000000000000:ℚ) (5279687427725,5284764250741), powerIntervalFromScaled (192456970491617783/250000000000000000:ℚ) (6804649016202,6808592085517)⟩⟩])))

private theorem firstLLChecked : firstLL.check smallRowParametersB2T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (15/32:ℚ) (1991154354864,2006298346192)⟩ ![
    ⟨⟨powerIntervalFromScaled (2414697937/6424368000:ℚ) (1243996085809,1256228638431), powerIntervalFromScaled (13928501391/34263296000:ℚ) (1470043853363,1483336003319)⟩,⟨powerIntervalFromScaled (179983699183651071/250000000000000000:ℚ) (6165646481514,6170134779102), powerIntervalFromScaled (48671869123465099/62500000000000000:ℚ) (6921028731596,6924862526968)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1928319747990,1943278365975), powerIntervalFromScaled (296642737/604646400:ℚ) (2194116525221,2209796930055)⟩,⟨powerIntervalFromScaled (161822176015251071/250000000000000000:ℚ) (5272217574044,5277298457381), powerIntervalFromScaled (44394846234833849/62500000000000000:ℚ) (6044814549786,6049395050266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1454517594598,1467742520344), powerIntervalFromScaled (561399637/1284873600:ℚ) (1714261087434,1728513794664)⟩,⟨powerIntervalFromScaled (173854254400026071/250000000000000000:ℚ) (5859124500871,5863839590019), powerIntervalFromScaled (47356109693533849/62500000000000000:ℚ) (6647440999098,6651526916800)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1991154354864,2006298346192), powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610)⟩ ![
    ⟨⟨powerIntervalFromScaled (13928501391/34263296000:ℚ) (1470043853363,1483336003319), powerIntervalFromScaled (22467920677/51394944000:ℚ) (1716202350727,1730462003142)⟩,⟨powerIntervalFromScaled (45524721342754647/62500000000000000:ℚ) (6272579637902,6276983366149), powerIntervalFromScaled (786832407080418553/1000000000000000000:ℚ) (7027002164160,7030733895973)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2194116525221,2209796930055), powerIntervalFromScaled (889928211/1713164800:ℚ) (2478186128510,2494470449022)⟩,⟨powerIntervalFromScaled (40749668556004647/62500000000000000:ℚ) (5328725372505,5333775146764), powerIntervalFromScaled (714425139894618553/1000000000000000000:ℚ) (6096328950022,6100870581488)⟩⟩,
    ⟨⟨powerIntervalFromScaled (561399637/1284873600:ℚ) (1714261087434,1728513794664), powerIntervalFromScaled (1507694311/3212184000:ℚ) (1996744228303,2011904254117)⟩,⟨powerIntervalFromScaled (43765707274160897/62500000000000000:ℚ) (5919165820206,5923838345981), powerIntervalFromScaled (762410683673318553/1000000000000000000:ℚ) (6708381220597,6712412420685)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610), powerIntervalFromScaled (13/32:ℚ) (1468012949623,1481296350485)⟩ ![
    ⟨⟨powerIntervalFromScaled (22467920677/51394944000:ℚ) (1716202350727,1730462003142), powerIntervalFromScaled (9617235707/20557977600:ℚ) (1982662656519,1997782148062)⟩,⟨powerIntervalFromScaled (73244939244939091/100000000000000000:ℚ) (6324023615903,6328385679668), powerIntervalFromScaled (790523412611263913/1000000000000000000:ℚ) (7075568026261,7079252179020)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2478186128510,2494470449022), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2780664906445,2797423936126)⟩,⟨powerIntervalFromScaled (65248521364299091/100000000000000000:ℚ) (5334626417015,5339672890455), powerIntervalFromScaled (714325034832963913/1000000000000000000:ℚ) (6095071843492,6099614431293)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1507694311/3212184000:ℚ) (1996744228303,2011904254117), powerIntervalFromScaled (3223779059/6424368000:ℚ) (2302179864374,2318109263754)⟩,⟨powerIntervalFromScaled (70041668088019091/100000000000000000:ℚ) (5921223092407,5925894143499), powerIntervalFromScaled (762469224853663913/1000000000000000000:ℚ) (6709139303730,6713169817886)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1468012949623,1481296350485), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (9617235707/20557977600:ℚ) (1982662656519,1997782148062), powerIntervalFromScaled (4269709643/8565824000:ℚ) (2269604513241,2285461419610)⟩,⟨powerIntervalFromScaled (146419909978231407/200000000000000000:ℚ) (6319578753685,6323944442251), powerIntervalFromScaled (157965331163559081/200000000000000000:ℚ) (7066391966848,7070085147720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2780664906445,2797423936126), powerIntervalFromScaled (296642737/513949440:ℚ) (3101682763442,3118776429872)⟩,⟨powerIntervalFromScaled (129753609772991407/200000000000000000:ℚ) (5289960178741,5295031391933), powerIntervalFromScaled (142005286165039081/200000000000000000:ℚ) (6041169002599,6045752228798)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3223779059/6424368000:ℚ) (2302179864374,2318109263754), powerIntervalFromScaled (429021187/803046000:ℚ) (2630768390646,2647312631666)⟩,⟨powerIntervalFromScaled (139182885737111407/200000000000000000:ℚ) (5865293217967,5870003976588), powerIntervalFromScaled (151574987006459081/200000000000000000:ℚ) (6649728786762,6653812665408)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB2T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (11/32:ℚ) (1028482640073,1039524042953)⟩ ![
    ⟨⟨powerIntervalFromScaled (4269709643/8565824000:ℚ) (2269604513241,2285461419610), powerIntervalFromScaled (3199226641/6046464000:ℚ) (2577197682006,2593655535238)⟩,⟨powerIntervalFromScaled (727351422154283611/1000000000000000000:ℚ) (6259351433812,6263765773258), powerIntervalFromScaled (784748589837507863/1000000000000000000:ℚ) (6999630907872,7003389232681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3101682763442,3118776429872), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3441363781089,3458641573035)⟩,⟨powerIntervalFromScaled (640852818374583611/1000000000000000000:ℚ) (5195251216045,5200373004285), powerIntervalFromScaled (701540764817407863/1000000000000000000:ℚ) (5935213704828,5939874698752)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/803046000:ℚ) (2630768390646,2647312631666), powerIntervalFromScaled (3640559933/6424368000:ℚ) (2982699218642,2999687978952)⟩,⟨powerIntervalFromScaled (686748177782883611/1000000000000000000:ℚ) (5751951452140,5756740210508), powerIntervalFromScaled (748632202097007863/1000000000000000000:ℚ) (6530721965855,6534910332847)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1028482640073,1039524042953), powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507)⟩ ![
    ⟨⟨powerIntervalFromScaled (3199226641/6046464000:ℚ) (2577197682006,2593655535238), powerIntervalFromScaled (28768595039/51394944000:ℚ) (2905603063502,2922511993972)⟩,⟨powerIntervalFromScaled (718212713803033143/1000000000000000000:ℚ) (6143953808472,6148458923300), powerIntervalFromScaled (4845615687885931/6250000000000000:ℚ) (6875933397547,6879809886743)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3441363781089,3458641573035), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3799826751999,3817128109876)⟩,⟨powerIntervalFromScaled (628751102212633143/1000000000000000000:ℚ) (5051514110195,5056707677703), powerIntervalFromScaled (269094492247441/390625000000000:ℚ) (5778271840458,5783042782606)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3640559933/6424368000:ℚ) (2982699218642,2999687978952), powerIntervalFromScaled (384895037/642436800:ℚ) (3358151994784,3375399875445)⟩,⟨powerIntervalFromScaled (672923925655733143/1000000000000000000:ℚ) (5582360027815,5587259202591), powerIntervalFromScaled (4592177227488431/6250000000000000:ℚ) (6353257596324,6357595702786)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (28768595039/51394944000:ℚ) (2905603063502,2922511993972), powerIntervalFromScaled (1595946611/2569747200:ℚ) (3625455252048,3642765959280)⟩,⟨powerIntervalFromScaled (667634078371191117/1000000000000000000:ℚ) (5517897595609,5522836720474), powerIntervalFromScaled (778272175158734071/1000000000000000000:ℚ) (6914781152137,6918620888804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3799826751999,3817128109876), powerIntervalFromScaled (296642737/428291200:ℚ) (4573549993145,4590378375356)⟩,⟨powerIntervalFromScaled (572872836763591117/1000000000000000000:ℚ) (4404886819915,4410324501271), powerIntervalFromScaled (688849806309034071/1000000000000000000:ℚ) (5777875663786,5782646875444)⟩⟩,
    ⟨⟨powerIntervalFromScaled (384895037/642436800:ℚ) (3358151994784,3375399875445), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4180299130419,4197451908364)⟩,⟨powerIntervalFromScaled (612165483462791117/1000000000000000000:ℚ) (4856632836074,4861913863996), powerIntervalFromScaled (733017282030534071/1000000000000000000:ℚ) (6331240967975,6335597135959)⟩⟩])

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB2T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB2T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1595946611/2569747200:ℚ) (3625455252048,3642765959280), powerIntervalFromScaled (927505853/1070728000:ℚ) (7364917274610,7375500521679)⟩,⟨powerIntervalFromScaled (82615202250202167/250000000000000000:ℚ) (1960152022369,1964964395609), powerIntervalFromScaled (382572237397712769/500000000000000000:ℚ) (6743811919091,6747810923217)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4573549993145,4590378375356), powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585)⟩,⟨powerIntervalFromScaled (55819880502552167/250000000000000000:ℚ) (1100784094045,1104445141465), powerIntervalFromScaled (335167500342862769/500000000000000000:ℚ) (5550781232762,5555700118927)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4180299130419,4197451908364), powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585)⟩,⟨powerIntervalFromScaled (55819880502552167/250000000000000000:ℚ) (1100784094045,1104445141465), powerIntervalFromScaled (354830043479162769/500000000000000000:ℚ) (6036582292713,6041168943626)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB2T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB2T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB2T2Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7364917274610,7375500521679), powerIntervalFromScaled (14280407417/12848736000:ℚ) (12510250537820,12523473731061)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (112719352842572833/250000000000000000:ℚ) (3096552979354,3102020174036)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585), powerIntervalFromScaled (296642737/256974720:ℚ) (13557132299060,13576607645381)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85827469283447833/250000000000000000:ℚ) (2073339403232,2078254095716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14279786340414,14303803284833)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85827469283447833/250000000000000000:ℚ) (2073339403232,2078254095716)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (14280407417/12848736000:ℚ) (12510250537820,12523473731061), powerIntervalFromScaled (2114076801/1713164800:ℚ) (15617151745334,15650025386070)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (378455020115934071/1000000000000000000:ℚ) (2393119568383,2398274580899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13557132299060,13576607645381), powerIntervalFromScaled (3263070107/2569747200:ℚ) (16592824766915,16632505922387)⟩,⟨powerIntervalFromScaled (87050205584083611/1000000000000000000:ℚ) (275208102984,276699990586), powerIntervalFromScaled (476703073747634071/1000000000000000000:ℚ) (3361074340892,3366593284779)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14279786340414,14303803284833), powerIntervalFromScaled (527096249/401523000:ℚ) (17804940879711,17853457372365)⟩,⟨powerIntervalFromScaled (159315609719483611/1000000000000000000:ℚ) (669830763193,672561068474), powerIntervalFromScaled (598798218745434071/1000000000000000000:ℚ) (4701366752699,4706709064530)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (2114076801/1713164800:ℚ) (15617151745334,15650025386070), powerIntervalFromScaled (8715372299/6424368000:ℚ) (19089991335832,19148302803516)⟩,⟨powerIntervalFromScaled (43650892899976071/250000000000000000:ℚ) (766533273661,769501585527), powerIntervalFromScaled (129508640364259081/200000000000000000:ℚ) (5275268546322,5280347773191)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2569747200:ℚ) (16592824766915,16632505922387), powerIntervalFromScaled (296642737/214145600:ℚ) (19954096850733,20019227799605)⟩,⟨powerIntervalFromScaled (68042718439501071/250000000000000000:ℚ) (1473185782880,1477437396883), powerIntervalFromScaled (146927140286039081/200000000000000000:ℚ) (6351824051697,6356163337675)⟩⟩,
    ⟨⟨powerIntervalFromScaled (527096249/401523000:ℚ) (17804940879711,17853457372365), powerIntervalFromScaled (2316775433/1606092000:ℚ) (21743059950897,21822866631440)⟩,⟨powerIntervalFromScaled (98345621259401071/250000000000000000:ℚ) (2533319865148,2538559395001), powerIntervalFromScaled (182999916922739081/200000000000000000:ℚ) (8774516738282,8776243046257)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB2T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576)⟩ ![
    ⟨⟨powerIntervalFromScaled (8715372299/6424368000:ℚ) (19089991335832,19148302803516), powerIntervalFromScaled (24291105191/17131648000:ℚ) (20964960104524,21038294084557)⟩,⟨powerIntervalFromScaled (14009534566187283/31250000000000000:ℚ) (3070588720572,3076049047952), powerIntervalFromScaled (179627440357142783/250000000000000000:ℚ) (6147693898272,6152196121800)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (19954096850733,20019227799605), powerIntervalFromScaled (296642737/205579776:ℚ) (21757904277277,21837835744597)⟩,⟨powerIntervalFromScaled (4177466075063227/7812500000000000:ℚ) (3979962562390,3985484009482), powerIntervalFromScaled (199615981858142783/250000000000000000:ℚ) (7180411111631,7183990847512)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (21743059950897,21822866631440), powerIntervalFromScaled (4841941303/3212184000:ℚ) (23868465783597,23966614777845)⟩,⟨powerIntervalFromScaled (348443343566647/488281250000000:ℚ) (6086119641378,6090669028225), powerIntervalFromScaled (252835457689342783/250000000000000000:ℚ) (10167109185879,10167363118987)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576), powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199)⟩ ![
    ⟨⟨powerIntervalFromScaled (24291105191/17131648000:ℚ) (20964960104524,21038294084557), powerIntervalFromScaled (38011826377/25697472000:ℚ) (22932957754409,23022917347383)⟩,⟨powerIntervalFromScaled (552459081059850969/1000000000000000000:ℚ) (4175837287803,4181328185973), powerIntervalFromScaled (843508191657097619/1000000000000000000:ℚ) (7784411202584,7787345574276)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (21757904277277,21837835744597), powerIntervalFromScaled (3856355581/2569747200:ℚ) (23644369688309,23740540799988)⟩,⟨powerIntervalFromScaled (631753498335150969/1000000000000000000:ℚ) (5087054154153,5092230539486), powerIntervalFromScaled (915270536917597619/1000000000000000000:ℚ) (8778340970181,8780062273623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4841941303/3212184000:ℚ) (23868465783597,23966614777845), powerIntervalFromScaled (252516587/160609200:ℚ) (26098847088386,26217212717914)⟩,⟨powerIntervalFromScaled (842809648967150969/1000000000000000000:ℚ) (7774925635399,7777870701605), powerIntervalFromScaled (1162937728710197619/1000000000000000000:ℚ) (12483436064612,12487609776375)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB2T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199), powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640)⟩ ![
    ⟨⟨powerIntervalFromScaled (38011826377/25697472000:ℚ) (22932957754409,23022917347383), powerIntervalFromScaled (15834797987/10278988800:ℚ) (24994458072128,25102694814708)⟩,⟨powerIntervalFromScaled (16400776853753221/25000000000000000:ℚ) (5377346241816,5382368527302), powerIntervalFromScaled (968184806330242599/1000000000000000000:ℚ) (9535309677311,9535992442564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (23644369688309,23740540799988), powerIntervalFromScaled (2669784633/1713164800:ℚ) (25613883117626,25727772942305)⟩,⟨powerIntervalFromScaled (18179306688503221/25000000000000000:ℚ) (6257082579845,6261498735066), powerIntervalFromScaled (1030692619089942599/1000000000000000000:ℚ) (10454255109290,10454955023801)⟩⟩,
    ⟨⟨powerIntervalFromScaled (252516587/160609200:ℚ) (26098847088386,26217212717914), powerIntervalFromScaled (5258722177/3212184000:ℚ) (28434736165928,28575247528936)⟩,⟨powerIntervalFromScaled (24315500188695721/25000000000000000:ℚ) (9599663920314,9600254123697), powerIntervalFromScaled (1315440077753042599/1000000000000000000:ℚ) (14961425694040,14970512501159)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640), powerIntervalFromScaled (23/32:ℚ) (4948924597559,4965295025746)⟩ ![
    ⟨⟨powerIntervalFromScaled (15834797987/10278988800:ℚ) (24994458072128,25102694814708), powerIntervalFromScaled (9499901003/6046464000:ℚ) (26060415111117,26178424470490)⟩,⟨powerIntervalFromScaled (405912226227224663/500000000000000000:ℚ) (7357928868178,7361326578464), powerIntervalFromScaled (491241758078071949/500000000000000000:ℚ) (9743278538069,9743659846845)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (25613883117626,25727772942305), powerIntervalFromScaled (3263070107/2055797760:ℚ) (26629901147546,26753217139460)⟩,⟨powerIntervalFromScaled (436883478502124663/500000000000000000:ℚ) (8198832995945,8201283453899), powerIntervalFromScaled (519981391526571949/500000000000000000:ℚ) (10592717103977,10593636345845)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5258722177/3212184000:ℚ) (28434736165928,28575247528936), powerIntervalFromScaled (10725834791/6424368000:ℚ) (29642407229129,29794731514437)⟩,⟨powerIntervalFromScaled (577926130917224663/500000000000000000:ℚ) (12371829784097,12375798687473), powerIntervalFromScaled (672057110275421949/500000000000000000:ℚ) (15443113026954,15453230327755)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4948924597559,4965295025746), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (9499901003/6046464000:ℚ) (26060415111117,26178424470490), powerIntervalFromScaled (6860360593/4282912000:ℚ) (27149917862465,27278130200272)⟩,⟨powerIntervalFromScaled (216387577571751279/250000000000000000:ℚ) (8085618015873,8088203867726), powerIntervalFromScaled (1042037742085069129/1000000000000000000:ℚ) (10623788954916,10624757791985)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (26629901147546,26753217139460), powerIntervalFromScaled (2076499159/1284873600:ℚ) (27666821608319,27799947987092)⟩,⟨powerIntervalFromScaled (230624728482476279/250000000000000000:ℚ) (8880559480717,8882146092820), powerIntervalFromScaled (1094219520767069129/1000000000000000000:ℚ) (11414669957939,11416946277119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10725834791/6424368000:ℚ) (29642407229129,29794731514437), powerIntervalFromScaled (2733556307/1606092000:ℚ) (30876646317523,31041285567656)⟩,⟨powerIntervalFromScaled (305937380522051279/250000000000000000:ℚ) (13454350568312,13460368159679), powerIntervalFromScaled (1418353278823469129/1000000000000000000:ℚ) (16712626466406,16725566642769)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB2T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB2T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (25/32:ℚ) (5910752364773,5925361677531)⟩ ![
    ⟨⟨powerIntervalFromScaled (6860360593/4282912000:ℚ) (27149917862465,27278130200272), powerIntervalFromScaled (167798991413/102789888000:ℚ) (28263020978363,28401872298545)⟩,⟨powerIntervalFromScaled (919104675233006661/1000000000000000000:ℚ) (8832513363539,8834163506546), powerIntervalFromScaled (550728207426694931/500000000000000000:ℚ) (11525778844503,11528245611778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (27666821608319,27799947987092), powerIntervalFromScaled (5636212003/3426329600:ℚ) (28724689746668,28868015407970)⟩,⟨powerIntervalFromScaled (970795049818406661/1000000000000000000:ℚ) (9573167202688,9573795595533), powerIntervalFromScaled (574035362897944931/500000000000000000:ℚ) (12249629004838,12253375401748)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2733556307/1606092000:ℚ) (30876646317523,31041285567656), powerIntervalFromScaled (2228523133/1284873600:ℚ) (32137514853566,32314977493462)⟩,⟨powerIntervalFromScaled (1291777520738806661/1000000000000000000:ℚ) (14567617562072,14575879248599), powerIntervalFromScaled (746383467172544931/500000000000000000:ℚ) (18016830580722,18032822499920)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5910752364773,5925361677531), powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212)⟩ ![
    ⟨⟨powerIntervalFromScaled (167798991413/102789888000:ℚ) (28263020978363,28401872298545), powerIntervalFromScaled (85474664297/51394944000:ℚ) (29399778198310,29549710064226)⟩,⟨powerIntervalFromScaled (243120151208456493/250000000000000000:ℚ) (9597639092440,9598232218071), powerIntervalFromScaled (1160731372999513563/1000000000000000000:ℚ) (12448648468320,12452758179222)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (28724689746668,28868015407970), powerIntervalFromScaled (8602639373/5139494400:ℚ) (29803550103728,29957468555138)⟩,⟨powerIntervalFromScaled (254661870416081493/250000000000000000:ℚ) (10275217238357,10275637661380), powerIntervalFromScaled (1201507222090713563/1000000000000000000:ℚ) (13096541203473,13101866541697)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2228523133/1284873600:ℚ) (32137514853566,32314977493462), powerIntervalFromScaled (5675503051/3212184000:ℚ) (33425073237951,33615873981505)⟩,⟨powerIntervalFromScaled (339982498088531493/250000000000000000:ℚ) (15710875213531,15721575208155), powerIntervalFromScaled (1567347764727413563/1000000000000000000:ℚ) (19354961091205,19374232408543)⟩⟩])

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB2T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212), powerIntervalFromScaled (53/64:ℚ) (6691820109273,6704452198860)⟩ ![
    ⟨⟨powerIntervalFromScaled (85474664297/51394944000:ℚ) (29399778198310,29549710064226), powerIntervalFromScaled (345048994369/205579776000:ℚ) (29977043649230,30132683089601)⟩,⟨powerIntervalFromScaled (52811672490887833/50000000000000000:ℚ) (10837143089110,10838456154220), powerIntervalFromScaled (1160952986534859363/1000000000000000000:ℚ) (12452141246133,12456257376290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (29803550103728,29957468555138), powerIntervalFromScaled (11569066743/6852659200:ℚ) (30350866096154,30510229932129)⟩,⟨powerIntervalFromScaled (54830532017977833/50000000000000000:ℚ) (11451343053256,11453682052851), powerIntervalFromScaled (1198707670787659363/1000000000000000000:ℚ) (13051723903416,13056963565716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5675503051/3212184000:ℚ) (33425073237951,33615873981505), powerIntervalFromScaled (22910402641/12848736000:ℚ) (34078879727912,34276544481503)⟩,⟨powerIntervalFromScaled (72938147689092833/50000000000000000:ℚ) (17416980262289,17431550212578), powerIntervalFromScaled (1575339125725059363/1000000000000000000:ℚ) (19500149328353,19519785046980)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6691820109273,6704452198860), powerIntervalFromScaled (27/32:ℚ) (6963624808685,6975465996348)⟩ ![
    ⟨⟨powerIntervalFromScaled (345048994369/205579776000:ℚ) (29977043649230,30132683089601), powerIntervalFromScaled (2321328877/1370531840:ℚ) (30560242381068,30721701835339)⟩,⟨powerIntervalFromScaled (270849509995208097/250000000000000000:ℚ) (11249169516167,11251165188502), powerIntervalFromScaled (1189850321631293063/1000000000000000000:ℚ) (12910252665232,12915223409299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (30350866096154,30510229932129), powerIntervalFromScaled (17501921483/10278988800:ℚ) (30903446538148,31068355836978)⟩,⟨powerIntervalFromScaled (280195071168308097/250000000000000000:ℚ) (11824139252410,11827125387593), powerIntervalFromScaled (1224515721795193063/1000000000000000000:ℚ) (13466731141110,13472772944558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22910402641/12848736000:ℚ) (34078879727912,34276544481503), powerIntervalFromScaled (11559396539/6424368000:ℚ) (34739380885254,34944040644912)⟩,⟨powerIntervalFromScaled (373395411962258097/250000000000000000:ℚ) (18031282038825,18047308592043), powerIntervalFromScaled (1612084202588593063/1000000000000000000:ℚ) (20172180705140,20193524211653)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6963624808685,6975465996348), powerIntervalFromScaled (55/64:ℚ) (7241177345675,7252159662312)⟩ ![
    ⟨⟨powerIntervalFromScaled (2321328877/1370531840:ℚ) (30560242381068,30721701835339), powerIntervalFromScaled (351349668731/205579776000:ℚ) (31149380868522,31316773448942)⟩,⟨powerIntervalFromScaled (138814430643442259/125000000000000000:ℚ) (11665346847023,11668055132611), powerIntervalFromScaled (243741267768720247/200000000000000000:ℚ) (13372951573179,13378810405594)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (30903446538148,31068355836978), powerIntervalFromScaled (2076499159/1209292800:ℚ) (31461296809004,31631852208292)⟩,⟨powerIntervalFromScaled (143104482606942259/125000000000000000:ℚ) (12198943043280,12202597688797), powerIntervalFromScaled (250042842955720247/200000000000000000:ℚ) (13884077521179,13890945464078)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11559396539/6424368000:ℚ) (34739380885254,34944040644912), powerIntervalFromScaled (4665436703/2569747200:ℚ) (35406583988258,35618370511181)⟩,⟨powerIntervalFromScaled (191053661945767259/125000000000000000:ℚ) (18652863800838,18670396400364), powerIntervalFromScaled (329773209013500247/200000000000000000:ℚ) (20852125945393,20875231779230)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7241177345675,7252159662312), powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633)⟩ ![
    ⟨⟨powerIntervalFromScaled (351349668731/205579776000:ℚ) (31149380868522,31316773448942), powerIntervalFromScaled (44312500739/25697472000:ℚ) (31744465534941,31917905021873)⟩,⟨powerIntervalFromScaled (1137584900820444223/1000000000000000000:ℚ) (12085574563375,12089025142884), powerIntervalFromScaled (49900806963715037/40000000000000000:ℚ) (13840135334948,13846915391746)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (31461296809004,31631852208292), powerIntervalFromScaled (296642737/171316480:ℚ) (32024422248049,32200724941049)⟩,⟨powerIntervalFromScaled (1168776494868644223/1000000000000000000:ℚ) (12575645335673,12579989397516), powerIntervalFromScaled (51032086640419037/40000000000000000:ℚ) (14303649936164,14311367522363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4665436703/2569747200:ℚ) (35406583988258,35618370511181), powerIntervalFromScaled (367743343/200761500:ℚ) (36080496257699,36299542056961)⟩,⟨powerIntervalFromScaled (1563305212794044223/1000000000000000000:ℚ) (19281647561220,19300735496732), powerIntervalFromScaled (67427355104067037/40000000000000000:ℚ) (21539905877331,21564828428620)⟩⟩]))

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB2T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB2T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633), powerIntervalFromScaled (57/64:ℚ) (7813580628345,7822636484416)⟩ ![
    ⟨⟨powerIntervalFromScaled (44312500739/25697472000:ℚ) (31744465534941,31917905021873), powerIntervalFromScaled (119216781031/68526592000:ℚ) (32345502753189,32525103590487)⟩,⟨powerIntervalFromScaled (36393926868218503/31250000000000000:ℚ) (12509754900094,12513977129499), powerIntervalFromScaled (638145491468842781/500000000000000000:ℚ) (14311703972127,14319438051498)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (32024422248049,32200724941049), powerIntervalFromScaled (35893771177/20557977600:ℚ) (32592828155269,32774979887288)⟩,⟨powerIntervalFromScaled (37268791596681003/31250000000000000:ℚ) (12954139552167,12959193470196), powerIntervalFromScaled (650639306308892781/500000000000000000:ℚ) (14725337744023,14733927985337)⟩⟩,
    ⟨⟨powerIntervalFromScaled (367743343/200761500:ℚ) (36080496257699,36299542056961), powerIntervalFromScaled (23743964389/12848736000:ℚ) (36761124857804,36987563197142)⟩,⟨powerIntervalFromScaled (49944022876837253/31250000000000000:ℚ) (19917557561364,19938249969067), powerIntervalFromScaled (861268471801592781/500000000000000000:ℚ) (22235443507423,22262237017008)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7813580628345,7822636484416), powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615)⟩ ![
    ⟨⟨powerIntervalFromScaled (119216781031/68526592000:ℚ) (32345502753189,32525103590487), powerIntervalFromScaled (180400340137/102789888000:ℚ) (32952498846483,33138376136947)⟩,⟨powerIntervalFromScaled (238315398287759813/200000000000000000:ℚ) (12937792689436,12942815600787), powerIntervalFromScaled (261003587963372539/200000000000000000:ℚ) (14787560018307,14796280581229)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (32592828155269,32774979887288), powerIntervalFromScaled (18095206957/10278988800:ℚ) (33166519791924,33354622856771)⟩,⟨powerIntervalFromScaled (243261906329359813/200000000000000000:ℚ) (13334321509634,13340105260246), powerIntervalFromScaled (265328522359852539/200000000000000000:ℚ) (15149032655729,15158518074418)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23743964389/12848736000:ℚ) (36761124857804,36987563197142), powerIntervalFromScaled (11976177413/6424368000:ℚ) (37448476897194,37682441785877)⟩,⟨powerIntervalFromScaled (326627840380059813/200000000000000000:ℚ) (20560520153199,20582866016102), powerIntervalFromScaled (351884900941972539/200000000000000000:ℚ) (22938663908395,22967382467908)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615), powerIntervalFromScaled (59/64:ℚ) (8409137236893,8415980486319)⟩ ![
    ⟨⟨powerIntervalFromScaled (180400340137/102789888000:ℚ) (32952498846483,33138376136947), powerIntervalFromScaled (72790203491/41115955200:ℚ) (33565460089216,33757729590110)⟩,⟨powerIntervalFromScaled (1218498181186592689/1000000000000000000:ℚ) (13369595217997,13375447520273), powerIntervalFromScaled (1333700237332482257/1000000000000000000:ℚ) (15267608385867,15277347556826)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (33166519791924,33354622856771), powerIntervalFromScaled (12162352217/6852659200:ℚ) (33745502381147,33939659617634)⟩,⟨powerIntervalFromScaled (1239900275730692689/1000000000000000000:ℚ) (13716089309473,13722622408327), powerIntervalFromScaled (1351893240084882257/1000000000000000000:ℚ) (15574628630891,15585031262195)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11976177413/6424368000:ℚ) (37448476897194,37682441785877), powerIntervalFromScaled (24160745263/12848736000:ℚ) (38142559429798,38384185617573)⟩,⟨powerIntervalFromScaled (1668095986257692689/1000000000000000000:ℚ) (21210463689979,21234511838221), powerIntervalFromScaled (1796345840078782257/1000000000000000000:ℚ) (23649494115282,23680191667262)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8409137236893,8415980486319), powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734)⟩ ![
    ⟨⟨powerIntervalFromScaled (72790203491/41115955200:ℚ) (33565460089216,33757729590110), powerIntervalFromScaled (30591779553/17131648000:ℚ) (34184392707750,34383170826397)⟩,⟨powerIntervalFromScaled (622684264913963277/500000000000000000:ℚ) (13805072095090,13811782175119), powerIntervalFromScaled (1362337085572513283/1000000000000000000:ℚ) (15751756243059,15762545810837)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (33745502381147,33939659617634), powerIntervalFromScaled (9195924847/5139494400:ℚ) (34329781108533,34530095897028)⟩,⟨powerIntervalFromScaled (631686379510513277/500000000000000000:ℚ) (14099343235713,14106644740490), powerIntervalFromScaled (1377029592635613283/1000000000000000000:ℚ) (16002021780675,16013363175383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24160745263/12848736000:ℚ) (38142559429798,38384185617573), powerIntervalFromScaled (243691357/128487360:ℚ) (38843379455740,39092802427860)⟩,⟨powerIntervalFromScaled (851539231943063277/500000000000000000:ℚ) (21867318424955,21893117536160), powerIntervalFromScaled (1833300245718813283/1000000000000000000:ℚ) (24367863028831,24400593366882)⟩⟩]))

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB2T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734), powerIntervalFromScaled (121/128:ℚ) (8871061772782,8876052236118)⟩ ![
    ⟨⟨powerIntervalFromScaled (30591779553/17131648000:ℚ) (34184392707750,34383170826397), powerIntervalFromScaled (737353046453/411159552000:ℚ) (34496100215741,34698176497963)⟩,⟨powerIntervalFromScaled (644902868080104629/500000000000000000:ℚ) (14534953565192,14543147529131), powerIntervalFromScaled (1359274694199443939/1000000000000000000:ℚ) (15699751792525,15710427442754)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (34329781108533,34530095897028), powerIntervalFromScaled (24621347171/13705318400:ℚ) (34623908134409,34827340634853)⟩,⟨powerIntervalFromScaled (652172288119254629/500000000000000000:ℚ) (14776349084614,14785046137515), powerIntervalFromScaled (1372191107888443939/1000000000000000000:ℚ) (15919466071822,15930624776057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (243691357/128487360:ℚ) (38843379455740,39092802427860), powerIntervalFromScaled (48946661837/25697472000:ℚ) (39196318201756,39449690601521)⟩,⟨powerIntervalFromScaled (877852205479604629/500000000000000000:ℚ) (22867427763011,22895949815315), powerIntervalFromScaled (1834426104555243939/1000000000000000000:ℚ) (24389856567901,24422649651432)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8871061772782,8876052236118), powerIntervalFromScaled (61/64:ℚ) (9027951223397,9032286512877)⟩ ![
    ⟨⟨powerIntervalFromScaled (737353046453/411159552000:ℚ) (34496100215741,34698176497963), powerIntervalFromScaled (370251691817/205579776000:ℚ) (34809302881201,35014706670635)⟩,⟨powerIntervalFromScaled (1303358103803473587/1000000000000000000:ℚ) (14759930059208,14768592703584), powerIntervalFromScaled (686699951004323321/500000000000000000:ℚ) (15940078101267,15951282358160)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (34623908134409,34827340634853), powerIntervalFromScaled (1483213685/822319104:ℚ) (34919361122703,35125937381733)⟩,⟨powerIntervalFromScaled (1316138895670273587/1000000000000000000:ℚ) (14973106823208,14982218346152), powerIntervalFromScaled (692261486559223321/500000000000000000:ℚ) (16130145041091,16141771237009)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48946661837/25697472000:ℚ) (39196318201756,39449690601521), powerIntervalFromScaled (24577526137/12848736000:ℚ) (39550943922214,39808299894537)⟩,⟨powerIntervalFromScaled (1773379902404973587/1000000000000000000:ℚ) (23206525950933,23235986400025), powerIntervalFromScaled (926379612199423321/500000000000000000:ℚ) (24748882653895,24782704223736)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9027951223397,9032286512877), powerIntervalFromScaled (123/128:ℚ) (9186300588151,9189961682435)⟩ ![
    ⟨⟨powerIntervalFromScaled (370251691817/205579776000:ℚ) (34809302881201,35014706670635), powerIntervalFromScaled (49576914721/27410636800:ℚ) (35124001469260,35332762189592)⟩,⟨powerIntervalFromScaled (263379499830717497/200000000000000000:ℚ) (14985790597832,14994928973661), powerIntervalFromScaled (1387513187447943707/1000000000000000000:ℚ) (16181363345670,16193103823906)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (34919361122703,35125937381733), powerIntervalFromScaled (74457326987/41115955200:ℚ) (35216140711307,35425886842309)⟩,⟨powerIntervalFromScaled (265580664660757497/200000000000000000:ℚ) (15170192295145,15179722893067), powerIntervalFromScaled (1396825652719643707/1000000000000000000:ℚ) (16341205113340,16353303814118)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24577526137/12848736000:ℚ) (39550943922214,39808299894537), powerIntervalFromScaled (49363442711/25697472000:ℚ) (39907257477382,40168631257747)⟩,⟨powerIntervalFromScaled (358212320650977497/200000000000000000:ℚ) (23547334615787,23577745739953), powerIntervalFromScaled (1871100094263443707/1000000000000000000:ℚ) (25109733348350,25144596563174)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9186300588151,9189961682435), powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992)⟩ ![
    ⟨⟨powerIntervalFromScaled (49576914721/27410636800:ℚ) (35124001469260,35332762189592), powerIntervalFromScaled (186701014499/102789888000:ℚ) (35440196742191,35652343896888)⟩,⟨powerIntervalFromScaled (10393936245868509/7812500000000000:ℚ) (15212524632570,15222145750565), powerIntervalFromScaled (1401614458663599881/1000000000000000000:ℚ) (16423596727200,16435881000240)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (35216140711307,35425886842309), powerIntervalFromScaled (6229497477/3426329600:ℚ) (35514247535872,35727189718771)⟩,⟨powerIntervalFromScaled (41863680114870911/31250000000000000:ℚ) (15367593727241,15377547948287), powerIntervalFromScaled (1409099040851899881/1000000000000000000:ℚ) (16552634108464,16565210268303)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49363442711/25697472000:ℚ) (39907257477382,40168631257747), powerIntervalFromScaled (12392958287/6424368000:ℚ) (40265259724325,40530685638490)⟩,⟨powerIntervalFromScaled (28261710004427643/15625000000000000:ℚ) (23889845653231,23921219711634), powerIntervalFromScaled (1889448632823799881/1000000000000000000:ℚ) (25472400434403,25508318434547)⟩⟩]))

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB2T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992), powerIntervalFromScaled (125/128:ℚ) (9507385249719,9509640338679)⟩ ![
    ⟨⟨powerIntervalFromScaled (186701014499/102789888000:ℚ) (35440196742191,35652343896888), powerIntervalFromScaled (749954395177/411159552000:ℚ) (35757889459430,35973452631481)⟩,⟨powerIntervalFromScaled (1343937042866607849/1000000000000000000:ℚ) (15440121733708,15450232564350), powerIntervalFromScaled (707851812371725983/500000000000000000:ℚ) (16666767564754,16679603164900)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (35514247535872,35727189718771), powerIntervalFromScaled (75050612461/41115955200:ℚ) (35813682229826,36029846710882)⟩,⟨powerIntervalFromScaled (1351342122234707849/1000000000000000000:ℚ) (15565299462114,15575681797825), powerIntervalFromScaled (710671516341775983/500000000000000000:ℚ) (16764419961719,16777478476022)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12392958287/6424368000:ℚ) (40265259724325,40530685638490), powerIntervalFromScaled (9956044717/5139494400:ℚ) (40624951516928,40894463980632)⟩,⟨powerIntervalFromScaled (1826443341080007849/1000000000000000000:ℚ) (24234051057277,24266400289985), powerIntervalFromScaled (953902379829275983/500000000000000000:ℚ) (25836875792780,25873861700259)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9507385249719,9509640338679), powerIntervalFromScaled (63/64:ℚ) (9670123614204,9671646619714)⟩ ![
    ⟨⟨powerIntervalFromScaled (749954395177/411159552000:ℚ) (35757889459430,35973452631481), powerIntervalFromScaled (7383379729/4030976000:ℚ) (36077080377597,36296089229256)⟩,⟨powerIntervalFromScaled (678718514142235967/500000000000000000:ℚ) (15668571587453,15679179061066), powerIntervalFromScaled (1429780595700038089/1000000000000000000:ℚ) (16910865291889,16924259710345)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (35813682229826,36029846710882), powerIntervalFromScaled (37673627599/20557977600:ℚ) (36114445424388,36333858515992)⟩,⟨powerIntervalFromScaled (681508152662035967/500000000000000000:ℚ) (15763297955887,15774112841379), powerIntervalFromScaled (1433557524373638089/1000000000000000000:ℚ) (16976550721471,16990096427004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9956044717/5139494400:ℚ) (40624951516928,40894463980632), powerIntervalFromScaled (24994307011/12848736000:ℚ) (40986333705924,41259967224594)⟩,⟨powerIntervalFromScaled (922071617017135967/500000000000000000:ℚ) (24579942918001,24613279546019), powerIntervalFromScaled (1926168395233838089/1000000000000000000:ℚ) (26203151399561,26241218318085)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9670123614204,9671646619714), powerIntervalFromScaled (127/128:ℚ) (9834328028494,9835099382546)⟩ ![
    ⟨⟨powerIntervalFromScaled (7383379729/4030976000:ℚ) (36077080377597,36296089229256), powerIntervalFromScaled (756255069539/411159552000:ℚ) (36397770250523,36620254523046)⟩,⟨powerIntervalFromScaled (685461857744685063/500000000000000000:ℚ) (15897863993184,15908975000007), powerIntervalFromScaled (360961320613607281/250000000000000000:ℚ) (17155879454147,17169840141080)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (36114445424388,36333858515992), powerIntervalFromScaled (296642737/161239040:ℚ) (36416537748585,36639225829058)⟩,⟨powerIntervalFromScaled (687330110084235063/500000000000000000:ℚ) (15961577775963,15972829590107), powerIntervalFromScaled (361435603263907281/250000000000000000:ℚ) (17189014547018,17203052222083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24994307011/12848736000:ℚ) (40986333705924,41259967224594), powerIntervalFromScaled (50197004459/25697472000:ℚ) (41349407138917,41627196307377)⟩,⟨powerIntervalFromScaled (930924524161035063/500000000000000000:ℚ) (24927513419359,24961849644656), powerIntervalFromScaled (486134865221882281/250000000000000000:ℚ) (26571219324020,26610380339014)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9834328028494,9835099382546), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (756255069539/411159552000:ℚ) (36397770250523,36620254523046), powerIntervalFromScaled (296642737/160609200:ℚ) (36719959829268,36945949342661)⟩,⟨powerIntervalFromScaled (692198512526037231/500000000000000000:ℚ) (16127988860807,16139610251069), powerIntervalFromScaled (728948798410430057/500000000000000000:ℚ) (17401799706478,17416334071083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (36416537748585,36639225829058), powerIntervalFromScaled (296642737/160609200:ℚ) (36719959829268,36945949342661)⟩,⟨powerIntervalFromScaled (693136887429137231/500000000000000000:ℚ) (16160127598873,16171820664477), powerIntervalFromScaled (728948798410430057/500000000000000000:ℚ) (17401799706478,17416334071083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50197004459/25697472000:ℚ) (41349407138917,41627196307377), powerIntervalFromScaled (3150337181/1606092000:ℚ) (41714172660409,41996152162590)⟩,⟨powerIntervalFromScaled (939780356945737231/500000000000000000:ℚ) (25276754837045,25312102842588), powerIntervalFromScaled (981458939406880057/500000000000000000:ℚ) (26941071726545,26981339905161)⟩⟩]))

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB2T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB2T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB2T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB2T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB2T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB2T2Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB2T2Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (98927592611,101094864832), powerIntervalFromScaled (4253796047/12848736000:ℚ) (949339668525,959892207055)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (253378212868894931/500000000000000000:ℚ) (3677508068672,3683047921189)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (440539807952,447045188525)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (258324592499444931/500000000000000000:ℚ) (3783647982970,3789185488117)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (98927592611,101094864832), powerIntervalFromScaled (739617643/2141456000:ℚ) (1038902921794,1050006497715)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (253378212868894931/500000000000000000:ℚ) (3677508068672,3683047921189)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199)⟩ ![
    ⟨⟨powerIntervalFromScaled (4253796047/12848736000:ℚ) (949339668525,959892207055), powerIntervalFromScaled (11290109653/25697472000:ℚ) (1734524846863,1748849542949)⟩,⟨powerIntervalFromScaled (85000961220101279/250000000000000000:ℚ) (2044022320731,2048911425265), powerIntervalFromScaled (618361358006942599/1000000000000000000:ℚ) (4929146760248,4934396594125)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (440539807952,447045188525), powerIntervalFromScaled (296642737/856582400:ℚ) (1044863455732,1056002373176)⟩,⟨powerIntervalFromScaled (102322140464426279/250000000000000000:ℚ) (2685497212292,2690815271572), powerIntervalFromScaled (669241344064242599/1000000000000000000:ℚ) (5537458456248,5542385577505)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/2141456000:ℚ) (1038902921794,1050006497715), powerIntervalFromScaled (5920919543/12848736000:ℚ) (1920066390352,1934999949742)⟩,⟨powerIntervalFromScaled (80347201050276279/250000000000000000:ℚ) (1881473369648,1886208850682), powerIntervalFromScaled (609405032680042599/1000000000000000000:ℚ) (4824436779592,4829731137001)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199), powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576)⟩ ![
    ⟨⟨powerIntervalFromScaled (11290109653/25697472000:ℚ) (1734524846863,1748849542949), powerIntervalFromScaled (5072547373/10278988800:ℚ) (2221658389637,2237404585572)⟩,⟨powerIntervalFromScaled (487602612050250969/1000000000000000000:ℚ) (3474780336767,3480311744891), powerIntervalFromScaled (623143972232497619/1000000000000000000:ℚ) (4985355507701,4990580056541)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (1044863455732,1056002373176), powerIntervalFromScaled (2076499159/5139494400:ℚ) (1450962545296,1464171969053)⟩,⟨powerIntervalFromScaled (564925873702150969/1000000000000000000:ℚ) (4315253449436,4320714142926), powerIntervalFromScaled (692110111345597619/1000000000000000000:ℚ) (5818166356504,5822909950674)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5920919543/12848736000:ℚ) (1920066390352,1934999949742), powerIntervalFromScaled (4441684257/8565824000:ℚ) (2468756644851,2485023479909)⟩,⟨powerIntervalFromScaled (462840722616550969/1000000000000000000:ℚ) (3218223949575,3223719003589), powerIntervalFromScaled (604589817883597619/1000000000000000000:ℚ) (4768439908625,4773756678158)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (5072547373/10278988800:ℚ) (2221658389637,2237404585572), powerIntervalFromScaled (3518156803/6424368000:ℚ) (2773145043558,2789894220585)⟩,⟨powerIntervalFromScaled (8057758601192079/15625000000000000:ℚ) (3773385060258,3778922990071), powerIntervalFromScaled (161973628502292783/250000000000000000:ℚ) (5279481079516,5284558014907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/5139494400:ℚ) (1450962545296,1464171969053), powerIntervalFromScaled (296642737/642436800:ℚ) (1928319747990,1943278365975)⟩,⟨powerIntervalFromScaled (2345148968505051/3906250000000000:ℚ) (4719402350354,4724737934640), powerIntervalFromScaled (181241024610817783/250000000000000000:ℚ) (6229139496652,6233577913280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4441684257/8565824000:ℚ) (2468756644851,2485023479909), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3091059993153,3108145177938)⟩,⟨powerIntervalFromScaled (15120982960656033/31250000000000000:ℚ) (3435719812142,3441247579334), powerIntervalFromScaled (155796172121942783/250000000000000000:ℚ) (4985834910968,4991059240038)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB2T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (15/32:ℚ) (1991154354864,2006298346192)⟩ ![
    ⟨⟨powerIntervalFromScaled (3518156803/6424368000:ℚ) (2773145043558,2789894220585), powerIntervalFromScaled (59073026407/102789888000:ℚ) (3073298217293,3090368836886)⟩,⟨powerIntervalFromScaled (139807878344476071/250000000000000000:ℚ) (4251391379658,4256866763477), powerIntervalFromScaled (39114688137533849/62500000000000000:ℚ) (5017072212966,5022282072941)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1928319747990,1943278365975), powerIntervalFromScaled (296642737/604646400:ℚ) (2194116525221,2209796930055)⟩,⟨powerIntervalFromScaled (161822176015251071/250000000000000000:ℚ) (5272217574044,5277298457381), powerIntervalFromScaled (44394846234833849/62500000000000000:ℚ) (6044814549786,6049395050266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3091059993153,3108145177938), powerIntervalFromScaled (10366582199/17131648000:ℚ) (3430138414904,3447412728283)⟩,⟨powerIntervalFromScaled (130881781059551071/250000000000000000:ℚ) (3858009855654,3863543039529), powerIntervalFromScaled (37127719702565099/62500000000000000:ℚ) (4646530145082,4651892270831)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1991154354864,2006298346192), powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610)⟩ ![
    ⟨⟨powerIntervalFromScaled (59073026407/102789888000:ℚ) (3073298217293,3090368836886), powerIntervalFromScaled (30927771983/51394944000:ℚ) (3389862995845,3407123404497)⟩,⟨powerIntervalFromScaled (35045587584285897/62500000000000000:ℚ) (4268160552930,4273632218149), powerIntervalFromScaled (626506970687418553/1000000000000000000:ℚ) (5025002025292,5030208165557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2194116525221,2209796930055), powerIntervalFromScaled (889928211/1713164800:ℚ) (2478186128510,2494470449022)⟩,⟨powerIntervalFromScaled (40749668556004647/62500000000000000:ℚ) (5328725372505,5333775146764), powerIntervalFromScaled (714425139894618553/1000000000000000000:ℚ) (6096328950022,6100870581488)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10366582199/17131648000:ℚ) (3430138414904,3447412728283), powerIntervalFromScaled (16291480141/25697472000:ℚ) (3787995043782,3805298243856)⟩,⟨powerIntervalFromScaled (32556994838292147/62500000000000000:ℚ) (3829680512727,3835215599440), powerIntervalFromScaled (590822950926318553/1000000000000000000:ℚ) (4609504296886,4614879251198)⟩⟩])

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB2T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610), powerIntervalFromScaled (27/64:ℚ) (1590894839442,1604684416799)⟩ ![
    ⟨⟨powerIntervalFromScaled (30927771983/51394944000:ℚ) (3389862995845,3407123404497), powerIntervalFromScaled (7440800323/12092928000:ℚ) (3554330677382,3571633996508)⟩,⟨powerIntervalFromScaled (57506420760479091/100000000000000000:ℚ) (4429706861566,4435137683226), powerIntervalFromScaled (304650040133232551/500000000000000000:ℚ) (4823214039632,4828508896911)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2478186128510,2494470449022), powerIntervalFromScaled (10975781269/20557977600:ℚ) (2627116108338,2643654623844)⟩,⟨powerIntervalFromScaled (66786214487119091/100000000000000000:ℚ) (5520671876031,5525609304784), powerIntervalFromScaled (350233883499982551/500000000000000000:ℚ) (5921858692664,5926529287931)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16291480141/25697472000:ℚ) (3787995043782,3805298243856), powerIntervalFromScaled (22216378083/34263296000:ℚ) (3974001024379,3991255532307)⟩,⟨powerIntervalFromScaled (53310205402489091/100000000000000000:ℚ) (3962299650670,3967823149975), powerIntervalFromScaled (284743437736382551/500000000000000000:ℚ) (4366624544704,4372072388303)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1590894839442,1604684416799), powerIntervalFromScaled (13/32:ℚ) (1468012949623,1481296350485)⟩ ![
    ⟨⟨powerIntervalFromScaled (7440800323/12092928000:ℚ) (3554330677382,3571633996508), powerIntervalFromScaled (2585522461/4111595520:ℚ) (3722937903653,3740248119025)⟩,⟨powerIntervalFromScaled (572706531099493569/1000000000000000000:ℚ) (4403005023832,4408443216708), powerIntervalFromScaled (606710579945763913/1000000000000000000:ℚ) (4793076753434,4798383783518)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/20557977600:ℚ) (2627116108338,2643654623844), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2780664906445,2797423936126)⟩,⟨powerIntervalFromScaled (666988949389393569/1000000000000000000:ℚ) (5510052442531,5514996352331), powerIntervalFromScaled (699432036850163913/1000000000000000000:ℚ) (5908976680118,5913656493765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22216378083/34263296000:ℚ) (3974001024379,3991255532307), powerIntervalFromScaled (34066173967/51394944000:ℚ) (4164743994424,4181906138389)⟩,⟨powerIntervalFromScaled (528540729163093569/1000000000000000000:ℚ) (3912506673813,3918035318994), powerIntervalFromScaled (564743545246063913/1000000000000000000:ℚ) (4313203916185,4318665103330)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1468012949623,1481296350485), powerIntervalFromScaled (25/64:ℚ) (1350357851361,1363111160289)⟩ ![
    ⟨⟨powerIntervalFromScaled (2585522461/4111595520:ℚ) (3722937903653,3740248119025), powerIntervalFromScaled (132058640609/205579776000:ℚ) (3895696401364,3912976501365)⟩,⟨powerIntervalFromScaled (113869608343131407/200000000000000000:ℚ) (4365057970506,4370506219460), powerIntervalFromScaled (603117705094571391/1000000000000000000:ℚ) (4751362352394,4756685760737)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2780664906445,2797423936126), powerIntervalFromScaled (3856355581/6852659200:ℚ) (2938848565129,2955793084219)⟩,⟨powerIntervalFromScaled (133013276686051407/200000000000000000:ℚ) (5486694123774,5491652180781), powerIntervalFromScaled (697345004815371391/1000000000000000000:ℚ) (5883046310894,5887744552187)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34066173967/51394944000:ℚ) (4164743994424,4181906138389), powerIntervalFromScaled (69615561619/102789888000:ℚ) (4360237528258,4377262475388)⟩,⟨powerIntervalFromScaled (104583888862671407/200000000000000000:ℚ) (3851421169292,3856954823736), powerIntervalFromScaled (558937096017471391/1000000000000000000:ℚ) (4248097803838,4253573906335)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1350357851361,1363111160289), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (132058640609/205579776000:ℚ) (3895696401364,3912976501365), powerIntervalFromScaled (16855144771/25697472000:ℚ) (4072617679620,4089829671486)⟩,⟨powerIntervalFromScaled (564990350416769759/1000000000000000000:ℚ) (4315978299473,4321438818024), powerIntervalFromScaled (119704656266659081/200000000000000000:ℚ) (4698190250432,4703533736378)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/6852659200:ℚ) (2938848565129,2955793084219), powerIntervalFromScaled (296642737/513949440:ℚ) (3101682763442,3118776429872)⟩,⟨powerIntervalFromScaled (662095674578169759/1000000000000000000:ℚ) (5450663942199,5455643527784), powerIntervalFromScaled (138841612991359081/200000000000000000:ℚ) (5844140172667,5848865740334)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69615561619/102789888000:ℚ) (4360237528258,4377262475388), powerIntervalFromScaled (2962448971/4282912000:ℚ) (4560494945486,4577336720990)⟩,⟨powerIntervalFromScaled (516239645466369759/1000000000000000000:ℚ) (3779234836648,3784772529545), powerIntervalFromScaled (110413833728779081/200000000000000000:ℚ) (4171500612140,4176992338748)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB2T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB2T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (11/32:ℚ) (1028482640073,1039524042953)⟩ ![
    ⟨⟨powerIntervalFromScaled (16855144771/25697472000:ℚ) (4072617679620,4089829671486), powerIntervalFromScaled (70203096643/102789888000:ℚ) (4438993576662,4455951527046)⟩,⟨powerIntervalFromScaled (541121822973483611/1000000000000000000:ℚ) (4050333899364,4055846004312), powerIntervalFromScaled (604447273199607863/1000000000000000000:ℚ) (4766785430259,4772102846991)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3101682763442,3118776429872), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3441363781089,3458641573035)⟩,⟨powerIntervalFromScaled (640852818374583611/1000000000000000000:ℚ) (5195251216045,5200373004285), powerIntervalFromScaled (701540764817407863/1000000000000000000:ℚ) (5935213704828,5939874698752)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2962448971/4282912000:ℚ) (4560494945486,4577336720990), powerIntervalFromScaled (37032601337/51394944000:ℚ) (4975353494613,4991686526285)⟩,⟨powerIntervalFromScaled (487548323049583611/1000000000000000000:ℚ) (3474210985217,3479742345034), powerIntervalFromScaled (555659546613007863/1000000000000000000:ℚ) (4211487959059,4216971790694)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1028482640073,1039524042953), powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507)⟩ ![
    ⟨⟨powerIntervalFromScaled (70203096643/102789888000:ℚ) (4438993576662,4455951527046), powerIntervalFromScaled (36492807101/51394944000:ℚ) (4822153626335,4838694171166)⟩,⟨powerIntervalFromScaled (526594496083633143/1000000000000000000:ℚ) (3891322446019,3896852992076), powerIntervalFromScaled (3681993253725931/6250000000000000:ℚ) (4589952023975,4595333572403)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3441363781089,3458641573035), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3799826751999,3817128109876)⟩,⟨powerIntervalFromScaled (628751102212633143/1000000000000000000:ℚ) (5051514110195,5056707677703), powerIntervalFromScaled (269094492247441/390625000000000:ℚ) (5778271840458,5783042782606)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37032601337/51394944000:ℚ) (4975353494613,4991686526285), powerIntervalFromScaled (19257907511/25697472000:ℚ) (5409421471571,5425048605519)⟩,⟨powerIntervalFromScaled (467959052648333143/1000000000000000000:ℚ) (3270736214915,3276241138250), powerIntervalFromScaled (836692076251639/1562500000000000:ℚ) (3988370134968,3993890563740)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (36492807101/51394944000:ℚ) (4822153626335,4838694171166), powerIntervalFromScaled (1963766233/2569747200:ℚ) (5639163587643,5654350155670)⟩,⟨powerIntervalFromScaled (466475658732191117/1000000000000000000:ℚ) (3255489091997,3260991281376), powerIntervalFromScaled (586617118875434071/1000000000000000000:ℚ) (4561294327946,4566685314805)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3799826751999,3817128109876), powerIntervalFromScaled (296642737/428291200:ℚ) (4573549993145,4590378375356)⟩,⟨powerIntervalFromScaled (572872836763591117/1000000000000000000:ℚ) (4404886819915,4410324501271), powerIntervalFromScaled (688849806309034071/1000000000000000000:ℚ) (5777875663786,5782646875444)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19257907511/25697472000:ℚ) (5409421471571,5425048605519), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6335575824675,6349165894069)⟩,⟨powerIntervalFromScaled (396994084892291117/1000000000000000000:ℚ) (2567622795381,2572881199790), powerIntervalFromScaled (527890334351834071/1000000000000000000:ℚ) (3905423199153,3910952499191)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB2T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB2T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1963766233/2569747200:ℚ) (5639163587643,5654350155670), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9594351158697,9596216634537)⟩,⟨powerIntervalFromScaled (27097299428752167/250000000000000000:ℚ) (380006232431,381880767326), powerIntervalFromScaled (281886820617962769/500000000000000000:ℚ) (4302306583693,4307770370972)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4573549993145,4590378375356), powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585)⟩,⟨powerIntervalFromScaled (55819880502552167/250000000000000000:ℚ) (1100784094045,1104445141465), powerIntervalFromScaled (335167500342862769/500000000000000000:ℚ) (5550781232762,5555700118927)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6335575824675,6349165894069), powerIntervalFromScaled (519/500:ℚ) (10822769010829,10826806200270)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (247066208766362769/500000000000000000:ℚ) (3543478736207,3549014949329)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB2T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB2T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB2T2Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9594351158697,9596216634537), powerIntervalFromScaled (15383866283/12848736000:ℚ) (14648555195963,14674957181425)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (135922287257/400000000000:ℚ) (2042269635484,2047157190302)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585), powerIntervalFromScaled (296642737/256974720:ℚ) (13557132299060,13576607645381)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85827469283447833/250000000000000000:ℚ) (2073339403232,2078254095716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10822769010829,10826806200270), powerIntervalFromScaled (8151707669/6424368000:ℚ) (16567102370496,16606600484307)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5329700484307/10000000000000:ℚ) (3960855798716,3966379460548)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (15383866283/12848736000:ℚ) (14648555195963,14674957181425), powerIntervalFromScaled (15788353/12092928:ℚ) (17599785094535,17646777845867)⟩,⟨powerIntervalFromScaled (196192495274383611/1000000000000000000:ℚ) (910001292357,913289355378), powerIntervalFromScaled (578130266095634071/1000000000000000000:ℚ) (4464508771393,4469929622530)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13557132299060,13576607645381), powerIntervalFromScaled (3263070107/2569747200:ℚ) (16592824766915,16632505922387)⟩,⟨powerIntervalFromScaled (87050205584083611/1000000000000000000:ℚ) (275208102984,276699990586), powerIntervalFromScaled (476703073747634071/1000000000000000000:ℚ) (3361074340892,3366593284779)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8151707669/6424368000:ℚ) (16567102370496,16606600484307), powerIntervalFromScaled (5928876341/4282912000:ℚ) (19925740558317,19990644854309)⟩,⟨powerIntervalFromScaled (388047212727683611/1000000000000000000:ℚ) (2482916959272,2488127484401), powerIntervalFromScaled (812516966939834071/1000000000000000000:ℚ) (7367167941304,7370556000290)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610)⟩ ![
    ⟨⟨powerIntervalFromScaled (15788353/12092928:ℚ) (17599785094535,17646777845867), powerIntervalFromScaled (69883017809/51394944000:ℚ) (19183005814838,19242042563743)⟩,⟨powerIntervalFromScaled (43682611670909091/100000000000000000:ℚ) (2955580816984,2961006712922), powerIntervalFromScaled (131383435568799081/200000000000000000:ℚ) (5388038887229,5393055038519)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2569747200:ℚ) (16592824766915,16632505922387), powerIntervalFromScaled (6822782951/5139494400:ℚ) (18232543388581,18284271748214)⟩,⟨powerIntervalFromScaled (33613008394709091/100000000000000000:ℚ) (2009841504112,2014699975355), powerIntervalFromScaled (112228019258219081/200000000000000000:ℚ) (4272762064435,4278232691910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5928876341/4282912000:ℚ) (19925740558317,19990644854309), powerIntervalFromScaled (37056471731/25697472000:ℚ) (21728220976637,21807902963574)⟩,⟨powerIntervalFromScaled (66942166308729091/100000000000000000:ℚ) (5539654371590,5544580138819), powerIntervalFromScaled (182700643565419081/200000000000000000:ℚ) (8753406578798,8755160467213)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (69883017809/51394944000:ℚ) (19183005814838,19242042563743), powerIntervalFromScaled (9083191921/6424368000:ℚ) (20838436478807,20910730810141)⟩,⟨powerIntervalFromScaled (132797244637576071/250000000000000000:ℚ) (3941391296938,3946917072377), powerIntervalFromScaled (769529873430818553/1000000000000000000:ℚ) (6800772693955,6804719351704)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/5139494400:ℚ) (18232543388581,18284271748214), powerIntervalFromScaled (296642737/214145600:ℚ) (19954096850733,20019227799605)⟩,⟨powerIntervalFromScaled (109035683981151071/250000000000000000:ℚ) (2948778522569,2954202173547), powerIntervalFromScaled (680379572377218553/1000000000000000000:ℚ) (5673621421311,5678462126352)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37056471731/25697472000:ℚ) (21728220976637,21807902963574), powerIntervalFromScaled (4817460677/3212184000:ℚ) (23613352990827,23709251141778)⟩,⟨powerIntervalFromScaled (196427623682551071/250000000000000000:ℚ) (7012261420250,7016007493631), powerIntervalFromScaled (1049381906594518553/1000000000000000000:ℚ) (10733998736628,10735144587981)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB2T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576)⟩ ![
    ⟨⟨powerIntervalFromScaled (9083191921/6424368000:ℚ) (20838436478807,20910730810141), powerIntervalFromScaled (75448052927/51394944000:ℚ) (22566416284795,22653216297757)⟩,⟨powerIntervalFromScaled (9736712818992079/15625000000000000:ℚ) (4985422009923,4990646528281), powerIntervalFromScaled (220000495687142783/250000000000000000:ℚ) (8285079754884,8287425491739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (19954096850733,20019227799605), powerIntervalFromScaled (296642737/205579776:ℚ) (21757904277277,21837835744597)⟩,⟨powerIntervalFromScaled (4177466075063227/7812500000000000:ℚ) (3979962562390,3985484009482), powerIntervalFromScaled (199615981858142783/250000000000000000:ℚ) (7180411111631,7183990847512)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/3212184000:ℚ) (23613352990827,23709251141778), powerIntervalFromScaled (13340966367/8565824000:ℚ) (25581526851590,25695119601846)⟩,⟨powerIntervalFromScaled (14072519869023329/15625000000000000:ℚ) (8572629123290,8574616045420), powerIntervalFromScaled (296048078289367783/250000000000000000:ℚ) (12820140115928,12824940786592)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576), powerIntervalFromScaled (19/32:ℚ) (3294395349507,3311613771680)⟩ ![
    ⟨⟨powerIntervalFromScaled (75448052927/51394944000:ℚ) (22566416284795,22653216297757), powerIntervalFromScaled (153678623413/102789888000:ℚ) (23457715018194,23552246418011)⟩,⟨powerIntervalFromScaled (2360950797065369/3125000000000000:ℚ) (6619138936134,6623249980822), powerIntervalFromScaled (896441098719897619/1000000000000000000:ℚ) (8513857219440,8515918674059)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (21757904277277,21837835744597), powerIntervalFromScaled (296642737/201548800:ℚ) (22690780042032,22778648916008)⟩,⟨powerIntervalFromScaled (1054145397357997/1562500000000000:ℚ) (5603483286171,5608369125833), powerIntervalFromScaled (819081348519597619/1000000000000000000:ℚ) (7454929887664,7458225403536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13340966367/8565824000:ℚ) (25581526851590,25695119601846), powerIntervalFromScaled (81529011887/51394944000:ℚ) (26596872846436,26719879475314)⟩,⟨powerIntervalFromScaled (6606345698377613/6250000000000000:ℚ) (10848933396728,10850265670484), powerIntervalFromScaled (1213204404450197619/1000000000000000000:ℚ) (13284328361674,13290015195997)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3294395349507,3311613771680), powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199)⟩ ![
    ⟨⟨powerIntervalFromScaled (153678623413/102789888000:ℚ) (23457715018194,23552246418011), powerIntervalFromScaled (39115285243/25697472000:ℚ) (24367273182615,24469860484718)⟩,⟨powerIntervalFromScaled (801734572426850969/1000000000000000000:ℚ) (7223738768951,7227274679359), powerIntervalFromScaled (947790379303245117/1000000000000000000:ℚ) (9241182137424,9242279575979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/201548800:ℚ) (22690780042032,22778648916008), powerIntervalFromScaled (3856355581/2569747200:ℚ) (23644369688309,23740540799988)⟩,⟨powerIntervalFromScaled (725041074810650969/1000000000000000000:ℚ) (6230112912869,6234550557170), powerIntervalFromScaled (874858410830245117/1000000000000000000:ℚ) (8213909769892,8216342019521)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81529011887/51394944000:ℚ) (26596872846436,26719879475314), powerIntervalFromScaled (20753056393/12848736000:ℚ) (27633119803771,27765924379296)⟩,⟨powerIntervalFromScaled (1115650355251050969/1000000000000000000:ℚ) (11744695833679,11747542556304), powerIntervalFromScaled (1277396768761045117/1000000000000000000:ℚ) (14329928895061,14337700320956)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB2T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199), powerIntervalFromScaled (21/32:ℚ) (4077158959393,4094368721398)⟩ ![
    ⟨⟨powerIntervalFromScaled (39115285243/25697472000:ℚ) (24367273182615,24469860484718), powerIntervalFromScaled (159243658531/102789888000:ℚ) (25295130140204,25406101901937)⟩,⟨powerIntervalFromScaled (423659725959084469/500000000000000000:ℚ) (7836229840748,7839105483319), powerIntervalFromScaled (998525515053142599/1000000000000000000:ℚ) (9978307581108,9978340187511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (23644369688309,23740540799988), powerIntervalFromScaled (15722065061/10278988800:ℚ) (24618721541933,24723564676745)⟩,⟨powerIntervalFromScaled (387514551243784469/500000000000000000:ℚ) (6872417342626,6876297141985), powerIntervalFromScaled (930271792533942599/1000000000000000000:ℚ) (8990900247770,8992339482126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20753056393/12848736000:ℚ) (27633119803771,27765924379296), powerIntervalFromScaled (28165146419/17131648000:ℚ) (28690312993423,28833304261767)⟩,⟨powerIntervalFromScaled (586952057016884469/500000000000000000:ℚ) (12656802336765,12661297175265), powerIntervalFromScaled (1341245751036142599/1000000000000000000:ℚ) (15394707389322,15404720096475)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4077158959393,4094368721398), powerIntervalFromScaled (43/64:ℚ) (4286713570445,4303795042731)⟩ ![
    ⟨⟨powerIntervalFromScaled (159243658531/102789888000:ℚ) (25295130140204,25406101901937), powerIntervalFromScaled (321269834621/205579776000:ℚ) (25765932799396,25881221247914)⟩,⟨powerIntervalFromScaled (916488350846667861/1000000000000000000:ℚ) (8795535838960,8797234609632), powerIntervalFromScaled (1000654986099610783/1000000000000000000:ℚ) (10009626392790,10009640906976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15722065061/10278988800:ℚ) (24618721541933,24723564676745), powerIntervalFromScaled (31740772859/20557977600:ℚ) (25113698175744,25223017519854)⟩,⟨powerIntervalFromScaled (848847491019567861/1000000000000000000:ℚ) (7857036282184,7859888198478), powerIntervalFromScaled (934834613293610783/1000000000000000000:ℚ) (9055875374732,9057226870835)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28165146419/17131648000:ℚ) (28690312993423,28833304261767), powerIntervalFromScaled (170474092199/102789888000:ℚ) (29226778378408,29375010217285)⟩,⟨powerIntervalFromScaled (1256006636168567861/1000000000000000000:ℚ) (13978707593693,13985765512692), powerIntervalFromScaled (1350033883036710783/1000000000000000000:ℚ) (15543161107768,15553495315329)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4286713570445,4303795042731), powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640)⟩ ![
    ⟨⟨powerIntervalFromScaled (321269834621/205579776000:ℚ) (25765932799396,25881221247914), powerIntervalFromScaled (16202617609/10278988800:ℚ) (26241324641782,26361013407230)⟩,⟨powerIntervalFromScaled (23483214466220721/25000000000000000:ℚ) (9120016386503,9121280583541), powerIntervalFromScaled (205000587619497559/200000000000000000:ℚ) (10369561061524,10370128180581)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31740772859/20557977600:ℚ) (25113698175744,25223017519854), powerIntervalFromScaled (2669784633/1713164800:ℚ) (25613883117626,25727772942305)⟩,⟨powerIntervalFromScaled (21852627907090721/25000000000000000:ℚ) (8203503202639,8205948024803), powerIntervalFromScaled (192335778320997559/200000000000000000:ℚ) (9441161050612,9441978054505)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170474092199/102789888000:ℚ) (29226778378408,29375010217285), powerIntervalFromScaled (42989326471/25697472000:ℚ) (29768496978874,29922068300148)⟩,⟨powerIntervalFromScaled (32135328413750721/25000000000000000:ℚ) (14462271349997,14470315019307), powerIntervalFromScaled (276221685477857559/200000000000000000:ℚ) (16071721999041,16083218136809)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB2T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640), powerIntervalFromScaled (45/64:ℚ) (4722579849909,4739243077124)⟩ ![
    ⟨⟨powerIntervalFromScaled (16202617609/10278988800:ℚ) (26241324641782,26361013407230), powerIntervalFromScaled (326834869739/205579776000:ℚ) (26721310418964,26845483621486)⟩,⟨powerIntervalFromScaled (240500690403500911/250000000000000000:ℚ) (9445840764275,9446651128958), powerIntervalFromScaled (524594715627871949/500000000000000000:ℚ) (10731105732223,10732246915048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (25613883117626,25727772942305), powerIntervalFromScaled (32334058333/20557977600:ℚ) (26119282184868,26237837360525)⟩,⟨powerIntervalFromScaled (224814652299600911/250000000000000000:ℚ) (8553267589228,8555279132071), powerIntervalFromScaled (494212402579821949/500000000000000000:ℚ) (9830114088675,9830367544768)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42989326471/25697472000:ℚ) (29768496978874,29922068300148), powerIntervalFromScaled (57813506523/34263296000:ℚ) (30315474258688,30474484541255)⟩,⟨powerIntervalFromScaled (328679998830800911/250000000000000000:ℚ) (14949392164090,14958453524150), powerIntervalFromScaled (706044761616321949/500000000000000000:ℚ) (16604281429778,16616974843993)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4722579849909,4739243077124), powerIntervalFromScaled (23/32:ℚ) (4948924597559,4965295025746)⟩ ![
    ⟨⟨powerIntervalFromScaled (326834869739/205579776000:ℚ) (26721310418964,26845483621486), powerIntervalFromScaled (164808693649/102789888000:ℚ) (27205894846775,27334637093272)⟩,⟨powerIntervalFromScaled (492254843569024663/500000000000000000:ℚ) (9772864505757,9773202383595), powerIntervalFromScaled (1073213102232811979/1000000000000000000:ℚ) (11094111411551,11095847478731)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32334058333/20557977600:ℚ) (26119282184868,26237837360525), powerIntervalFromScaled (3263070107/2055797760:ℚ) (26629901147546,26753217139460)⟩,⟨powerIntervalFromScaled (462153431864224663/500000000000000000:ℚ) (8906185443495,8907738010771), powerIntervalFromScaled (1015071106851611979/1000000000000000000:ℚ) (10222248874084,10222587508465)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57813506523/34263296000:ℚ) (30315474258688,30474484541255), powerIntervalFromScaled (87461866627/51394944000:ℚ) (30867715640393,31032264926414)⟩,⟨powerIntervalFromScaled (671963035555224663/500000000000000000:ℚ) (15439936503488,15450046933506), powerIntervalFromScaled (1442975885547011979/1000000000000000000:ℚ) (17140701481856,17154626935617)⟩⟩])

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB2T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4948924597559,4965295025746), powerIntervalFromScaled (47/64:ℚ) (5180898604923,5196918594158)⟩ ![
    ⟨⟨powerIntervalFromScaled (164808693649/102789888000:ℚ) (27205894846775,27334637093272), powerIntervalFromScaled (332399904857/205579776000:ℚ) (27695082605847,27828478986781)⟩,⟨powerIntervalFromScaled (503424085866448249/500000000000000000:ℚ) (10100794335325,10100946998807), powerIntervalFromScaled (1097072620735969129/1000000000000000000:ℚ) (11458432872700,11460784010443)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (26629901147546,26753217139460), powerIntervalFromScaled (10975781269/6852659200:ℚ) (27145745729340,27273918593450)⟩,⟨powerIntervalFromScaled (474624400904998249/500000000000000000:ℚ) (9262117229037,9263185612212), powerIntervalFromScaled (1041616581402869129/1000000000000000000:ℚ) (10617479856076,10618438611792)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87461866627/51394944000:ℚ) (30867715640393,31032264926414), powerIntervalFromScaled (176406946939/102789888000:ℚ) (31425226505880,31595415397061)⟩,⟨powerIntervalFromScaled (686515125547348249/500000000000000000:ℚ) (15933774009738,15944964330290), powerIntervalFromScaled (1473766261763969129/1000000000000000000:ℚ) (17680847368711,17696039044182)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5180898604923,5196918594158), powerIntervalFromScaled (95/128:ℚ) (5299001517864,5314824245869)⟩ ![
    ⟨⟨powerIntervalFromScaled (332399904857/205579776000:ℚ) (27695082605847,27828478986781), powerIntervalFromScaled (667582327273/411159552000:ℚ) (27941404187816,28077159695143)⟩,⟨powerIntervalFromScaled (1042470845202298739/1000000000000000000:ℚ) (10630278203281,10631257415465), powerIntervalFromScaled (1095781214735738213/1000000000000000000:ℚ) (11438617724042,11440934953818)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/6852659200:ℚ) (27145745729340,27273918593450), powerIntervalFromScaled (66151330351/41115955200:ℚ) (27405629403563,27536266908197)⟩,⟨powerIntervalFromScaled (987537157551598739/1000000000000000000:ℚ) (9817124893762,9817397548107), powerIntervalFromScaled (1041691936041138213/1000000000000000000:ℚ) (10618608600608,10619569159538)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176406946939/102789888000:ℚ) (31425226505880,31595415397061), powerIntervalFromScaled (354297107563/205579776000:ℚ) (31705959665925,31879006259182)⟩,⟨powerIntervalFromScaled (1415485235205598739/1000000000000000000:ℚ) (16662989582872,16675816576233), powerIntervalFromScaled (1475965871139638213/1000000000000000000:ℚ) (17719638893538,17734922473499)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5299001517864,5314824245869), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (667582327273/411159552000:ℚ) (27941404187816,28077159695143), powerIntervalFromScaled (20948901401/12848736000:ℚ) (28188878342169,28327014428419)⟩,⟨powerIntervalFromScaled (263412304489226279/250000000000000000:ℚ) (10798202591858,10799452353212), powerIntervalFromScaled (138431042584236823/125000000000000000:ℚ) (11618033402957,11620659530074)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66151330351/41115955200:ℚ) (27405629403563,27536266908197), powerIntervalFromScaled (2076499159/1284873600:ℚ) (27666821608319,27799947987092)⟩,⟨powerIntervalFromScaled (250017934882901279/250000000000000000:ℚ) (10001054218380,10001055807198), powerIntervalFromScaled (131842712067649323/125000000000000000:ℚ) (10814659140598,10815935628780)⟩⟩,
    ⟨⟨powerIntervalFromScaled (354297107563/205579776000:ℚ) (31705959665925,31879006259182), powerIntervalFromScaled (3706045013/2141456000:ℚ) (31988012197030,32163941850965)⟩,⟨powerIntervalFromScaled (357526191441951279/250000000000000000:ℚ) (16916499815329,16929907196162), powerIntervalFromScaled (186392635366061823/125000000000000000:ℚ) (17988002156489,18003925038497)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB2T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB2T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB2T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB2T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (97/128:ℚ) (5539448876626,5554832157213)⟩ ![
    ⟨⟨powerIntervalFromScaled (20948901401/12848736000:ℚ) (28188878342169,28327014428419), powerIntervalFromScaled (673147362391/411159552000:ℚ) (28437505644332,28578043821600)⟩,⟨powerIntervalFromScaled (1064784966680147203/1000000000000000000:ℚ) (10966320391100,10967844962033), powerIntervalFromScaled (559536783579444931/500000000000000000:ℚ) (11797689590911,11800629220733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (27666821608319,27799947987092), powerIntervalFromScaled (889928211/548212736:ℚ) (27929323046369,28064962605572)⟩,⟨powerIntervalFromScaled (1012579293295147203/1000000000000000000:ℚ) (10185395282371,10185677255247), powerIntervalFromScaled (533882722778044931/500000000000000000:ℚ) (11011457623894,11013056642263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3706045013/2141456000:ℚ) (31988012197030,32163941850965), powerIntervalFromScaled (357263534933/205579776000:ℚ) (32271384760781,32450222902918)⟩,⟨powerIntervalFromScaled (1444698352166247203/1000000000000000000:ℚ) (17170776556705,17184771844541), powerIntervalFromScaled (753145737645344931/500000000000000000:ℚ) (18257208653099,18273778922724)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5539448876626,5554832157213), powerIntervalFromScaled (49/64:ℚ) (5661797155257,5676937917109)⟩ ![
    ⟨⟨powerIntervalFromScaled (673147362391/411159552000:ℚ) (28437505644332,28578043821600), powerIntervalFromScaled (13518597599/8223191040:ℚ) (28687286667630,28830248507390)⟩,⟨powerIntervalFromScaled (1075877952458735179/1000000000000000000:ℚ) (11134615331106,11136418897917), powerIntervalFromScaled (565328370185381303/500000000000000000:ℚ) (11977569489802,11980827150744)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/548212736:ℚ) (27929323046369,28064962605572), powerIntervalFromScaled (33520629281/20557977600:ℚ) (28193134417715,28331311536070)⟩,⟨powerIntervalFromScaled (1025059692662435179/1000000000000000000:ℚ) (10370404797254,10370973234106), powerIntervalFromScaled (540381521619381303/500000000000000000:ℚ) (11208987742476,11210915829187)⟩⟩,
    ⟨⟨powerIntervalFromScaled (357263534933/205579776000:ℚ) (32271384760781,32450222902918), powerIntervalFromScaled (179373374309/102789888000:ℚ) (32556078016341,32737850142906)⟩,⟨powerIntervalFromScaled (1459265864103635179/1000000000000000000:ℚ) (17425804527662,17440395172645), powerIntervalFromScaled (760708451961181303/500000000000000000:ℚ) (18527242669425,18544468341084)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5661797155257,5676937917109), powerIntervalFromScaled (99/128:ℚ) (5785564359981,5800447186901)⟩ ![
    ⟨⟨powerIntervalFromScaled (13518597599/8223191040:ℚ) (28687286667630,28830248507390), powerIntervalFromScaled (39924258677/24185856000:ℚ) (28938221983310,29083629116223)⟩,⟨powerIntervalFromScaled (1086928037943361131/1000000000000000000:ℚ) (11303071339608,11305158014776), powerIntervalFromScaled (1142197708221123367/1000000000000000000:ℚ) (12157656497817,12161236641616)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33520629281/20557977600:ℚ) (28193134417715,28331311536070), powerIntervalFromScaled (67337901299/41115955200:ℚ) (28458256419628,28598995548037)⟩,⟨powerIntervalFromScaled (1037512812951861131/1000000000000000000:ℚ) (10556067038170,10556927958062), powerIntervalFromScaled (1093734351402523367/1000000000000000000:ℚ) (11407233402905,11409497033449)⟩⟩,
    ⟨⟨powerIntervalFromScaled (179373374309/102789888000:ℚ) (32556078016341,32737850142906), powerIntervalFromScaled (120076654101/68526592000:ℚ) (32842092620473,33026824296171)⟩,⟨powerIntervalFromScaled (1473807172814461131/1000000000000000000:ℚ) (17681568613453,17696761996517), powerIntervalFromScaled (1536517226215923367/1000000000000000000:ℚ) (18798088655355,18815977672464)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5785564359981,5800447186901), powerIntervalFromScaled (25/32:ℚ) (5910752364773,5925361677531)⟩ ![
    ⟨⟨powerIntervalFromScaled (39924258677/24185856000:ℚ) (28938221983310,29083629116223), powerIntervalFromScaled (170373728767/102789888000:ℚ) (29190312160549,29338186276276)⟩,⟨powerIntervalFromScaled (1097935087317506661/1000000000000000000:ℚ) (11471672537382,11474046359862), powerIntervalFromScaled (1153696320316902611/1000000000000000000:ℚ) (12337934204938,12341841206929)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67337901299/41115955200:ℚ) (28458256419628,28598995548037), powerIntervalFromScaled (5636212003/3426329600:ℚ) (28724689746668,28868015407970)⟩,⟨powerIntervalFromScaled (1049938530949306661/1000000000000000000:ℚ) (10742366491980,10743525853254), powerIntervalFromScaled (1106679233486302611/1000000000000000000:ℚ) (11606178720294,11608784307611)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120076654101/68526592000:ℚ) (32842092620473,33026824296171), powerIntervalFromScaled (90428293997/51394944000:ℚ) (33129429227550,33317146085349)⟩,⟨powerIntervalFromScaled (1488322151033806661/1000000000000000000:ℚ) (17938053860187,17953857293239), powerIntervalFromScaled (1551592301224202611/1000000000000000000:ℚ) (19069731220922,19088291456051)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB2T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5910752364773,5925361677531), powerIntervalFromScaled (101/128:ℚ) (6037363027211,6051683084800)⟩ ![
    ⟨⟨powerIntervalFromScaled (170373728767/102789888000:ℚ) (29190312160549,29338186276276), powerIntervalFromScaled (684277432627/411159552000:ℚ) (29443557766478,29593920613492)⟩,⟨powerIntervalFromScaled (1386123707831361/1250000000000000:ℚ) (11640403233799,11643068169320), powerIntervalFromScaled (1165152427926113563/1000000000000000000:ℚ) (12518386388624,12522624548019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (28724689746668,28868015407970), powerIntervalFromScaled (67931186773/41115955200:ℚ) (28992435090710,29138371879432)⟩,⟨powerIntervalFromScaled (331980226524059/312500000000000:ℚ) (10929287851273,10930751551686), powerIntervalFromScaled (1119597554520113563/1000000000000000000:ℚ) (11805808012526,11808761907126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (90428293997/51394944000:ℚ) (33129429227550,33317146085349), powerIntervalFromScaled (363196389673/205579776000:ℚ) (33418088489581,33608816230494)⟩,⟨powerIntervalFromScaled (939256670603243/625000000000000:ℚ) (18195245471201,18211666197300), powerIntervalFromScaled (1566641989626313563/1000000000000000000:ℚ) (19342155132766,19361394387803)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (6037363027211,6051683084800), powerIntervalFromScaled (51/64:ℚ) (6165398188780,6179413089650)⟩ ![
    ⟨⟨powerIntervalFromScaled (684277432627/411159552000:ℚ) (29443557766478,29593920613492), powerIntervalFromScaled (343529975093/205579776000:ℚ) (29697959366193,29850832751593)⟩,⟨powerIntervalFromScaled (22396390838821183/20000000000000000:ℚ) (11809247922583,11812207863948), powerIntervalFromScaled (1176565883943742741/1000000000000000000:ℚ) (12698997009648,12703570549824)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67931186773/41115955200:ℚ) (28992435090710,29138371879432), powerIntervalFromScaled (6822782951/4111595520:ℚ) (29261493140961,29410065723076)⟩,⟨powerIntervalFromScaled (21494145487285183/20000000000000000:ℚ) (11116816008656,11118589885520), powerIntervalFromScaled (1132489181092042741/1000000000000000000:ℚ) (12006105794726,12009414284812)⟩⟩,
    ⟨⟨powerIntervalFromScaled (363196389673/205579776000:ℚ) (33418088489581,33608816230494), powerIntervalFromScaled (3575290229/2015488000:ℚ) (33708071056226,33901835449092)⟩,⟨powerIntervalFromScaled (30345452285027183/20000000000000000:ℚ) (18453128803594,18470173997131), powerIntervalFromScaled (1581666153693642741/1000000000000000000:ℚ) (19615345310705,19635271317012)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6165398188780,6179413089650), powerIntervalFromScaled (103/128:ℚ) (6294859675173,6308553358439)⟩ ![
    ⟨⟨powerIntervalFromScaled (343529975093/205579776000:ℚ) (29697959366193,29850832751593), powerIntervalFromScaled (137968493549/82231910400:ℚ) (29953517522769,30108923312100)⟩,⟨powerIntervalFromScaled (1130696682941492409/1000000000000000000:ℚ) (11978191277709,11981450045092), powerIntervalFromScaled (59396827142973409/50000000000000000:ℚ) (12879750208110,12884663276884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (29261493140961,29410065723076), powerIntervalFromScaled (22841490749/13705318400:ℚ) (29531864583986,29683097696675)⟩,⟨powerIntervalFromScaled (1087050060418292409/1000000000000000000:ℚ) (11304936051262,11307025881590), powerIntervalFromScaled (57267699065848409/50000000000000000:ℚ) (12207056773973,12210726085572)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3575290229/2015488000:ℚ) (33708071056226,33901835449092), powerIntervalFromScaled (366162817043/205579776000:ℚ) (33999377574814,34196204456089)⟩,⟨powerIntervalFromScaled (1531707851944792409/1000000000000000000:ℚ) (18711689364851,18729366131737), powerIntervalFromScaled (79833232862918409/50000000000000000:ℚ) (19889286824444,19909907243020)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6294859675173,6308553358439), powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212)⟩ ![
    ⟨⟨powerIntervalFromScaled (137968493549/82231910400:ℚ) (29953517522769,30108923312100), powerIntervalFromScaled (86578123163/51394944000:ℚ) (30210232797282,30368192914345)⟩,⟨powerIntervalFromScaled (285382564818606493/250000000000000000:ℚ) (12147218149449,12150779490706), powerIntervalFromScaled (1199264260724915963/1000000000000000000:ℚ) (13060630299563,13065886969486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22841490749/13705318400:ℚ) (29531864583986,29683097696675), powerIntervalFromScaled (8602639373/5139494400:ℚ) (29803550103728,29957468555138)⟩,⟨powerIntervalFromScaled (274841241349031493/250000000000000000:ℚ) (11493633255504,11496044756157), powerIntervalFromScaled (1158191824804215963/1000000000000000000:ℚ) (12408645844207,12412682141295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (366162817043/205579776000:ℚ) (33999377574814,34196204456089), powerIntervalFromScaled (45955753841/25697472000:ℚ) (34292008690361,34491923963903)⟩,⟨powerIntervalFromScaled (386529066119731493/250000000000000000:ℚ) (18970912809595,18989228187442), powerIntervalFromScaled (1611637365680715963/1000000000000000000:ℚ) (20163964890361,20185287312005)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB2T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB2T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212), powerIntervalFromScaled (105/128:ℚ) (6558068847938,6571071281957)⟩ ![
    ⟨⟨powerIntervalFromScaled (86578123163/51394944000:ℚ) (30210232797282,30368192914345), powerIntervalFromScaled (695407502863/411159552000:ℚ) (30468105748816,30628642175494)⟩,⟨powerIntervalFromScaled (1152320142333191067/1000000000000000000:ℚ) (12316313560595,12320181151563), powerIntervalFromScaled (1210548895124159363/1000000000000000000:ℚ) (13241621771327,13247226039969)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (29803550103728,29957468555138), powerIntervalFromScaled (69117757721/41115955200:ℚ) (30076550381530,30233179050537)⟩,⟨powerIntervalFromScaled (1111651872977791067/1000000000000000000:ℚ) (11682893082054,11685631909889), powerIntervalFromScaled (1171002582628459363/1000000000000000000:ℚ) (12610858081371,12615267466014)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45955753841/25697472000:ℚ) (34292008690361,34491923963903), powerIntervalFromScaled (123043081471/68526592000:ℚ) (34585965045590,34788994682447)⟩,⟨powerIntervalFromScaled (1560497731641091067/1000000000000000000:ℚ) (19230784936453,19249745894757), powerIntervalFromScaled (1626584145819459363/1000000000000000000:ℚ) (20439364868444,20461396813920)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6558068847938,6571071281957), powerIntervalFromScaled (53/64:ℚ) (6691820109273,6704452198860)⟩ ![
    ⟨⟨powerIntervalFromScaled (695407502863/411159552000:ℚ) (30468105748816,30628642175494), powerIntervalFromScaled (349095010211/205579776000:ℚ) (30727136934484,30890271710557)⟩,⟨powerIntervalFromScaled (58153310243417833/50000000000000000:ℚ) (12485462702786,12489640147594), powerIntervalFromScaled (610895152571289839/500000000000000000:ℚ) (13422709278894,13428665069136)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69117757721/41115955200:ℚ) (30076550381530,30233179050537), powerIntervalFromScaled (11569066743/6852659200:ℚ) (30350866096154,30510229932129)⟩,⟨powerIntervalFromScaled (56195533406987833/50000000000000000:ℚ) (11872701171009,11875772923034), powerIntervalFromScaled (591893063649889839/500000000000000000:ℚ) (12813678738733,12818467251219)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123043081471/68526592000:ℚ) (34585965045590,34788994682447), powerIntervalFromScaled (185306229049/102789888000:ℚ) (34881247280943,35087417319144)⟩,⟨powerIntervalFromScaled (78742606727287833/50000000000000000:ℚ) (19491291685022,19510905125354), powerIntervalFromScaled (820752433000639839/500000000000000000:ℚ) (20715472259284,20738221179486)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6691820109273,6704452198860), powerIntervalFromScaled (107/128:ℚ) (6827004845893,6839249904553)⟩ ![
    ⟨⟨powerIntervalFromScaled (349095010211/205579776000:ℚ) (30727136934484,30890271710557), powerIntervalFromScaled (700972537981/411159552000:ℚ) (30987326909440,31153082132408)⟩,⟨powerIntervalFromScaled (1173768320961862743/1000000000000000000:ℚ) (12654650932987,12659141764365), powerIntervalFromScaled (1232988351338193063/1000000000000000000:ℚ) (13603877642484,13610188802812)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (30350866096154,30510229932129), powerIntervalFromScaled (13942208639/8223191040:ℚ) (30626497923805,30788621946378)⟩,⟨powerIntervalFromScaled (1136141237128862743/1000000000000000000:ℚ) (12063043337263,12066453550795), powerIntervalFromScaled (1196542332735193063/1000000000000000000:ℚ) (13017093242397,13022266861379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185306229049/102789888000:ℚ) (34881247280943,35087417319144), powerIntervalFromScaled (372095671783/205579776000:ℚ) (35177856034603,35387192578953)⟩,⟨powerIntervalFromScaled (1589179355607762743/1000000000000000000:ℚ) (19752419132925,19772691889114), powerIntervalFromScaled (1656399395992693063/1000000000000000000:ℚ) (20992272701211,21015745977331)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6827004845893,6839249904553), powerIntervalFromScaled (27/32:ℚ) (6963624808685,6975465996348)⟩ ![
    ⟨⟨powerIntervalFromScaled (700972537981/411159552000:ℚ) (30987326909440,31153082132408), powerIntervalFromScaled (35187752777/20557977600:ℚ) (31248676226896,31417074051799)⟩,⟨powerIntervalFromScaled (296106591500458097/250000000000000000:ℚ) (12823863770101,12828671449686), powerIntervalFromScaled (1244142895713392283/1000000000000000000:ℚ) (13785111843725,13791782148520)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13942208639/8223191040:ℚ) (30626497923805,30788621946378), powerIntervalFromScaled (17501921483/10278988800:ℚ) (30903446538148,31068355836978)⟩,⟨powerIntervalFromScaled (287085866859583097/250000000000000000:ℚ) (12253905566079,12257659718895), powerIntervalFromScaled (1209271074231292283/1000000000000000000:ℚ) (13221087187000,13226651829635)⟩⟩,
    ⟨⟨powerIntervalFromScaled (372095671783/205579776000:ℚ) (35177856034603,35387192578953), powerIntervalFromScaled (31131573789/17131648000:ℚ) (35475791942511,35688321164377)⟩,⟨powerIntervalFromScaled (400869819629533097/250000000000000000:ℚ) (20014153492993,20035092331313), powerIntervalFromScaled (1671267606971192283/1000000000000000000:ℚ) (21269751967484,21293956911178)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB2T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6963624808685,6975465996348), powerIntervalFromScaled (217/256:ℚ) (7032473543164,7044106432611)⟩ ![
    ⟨⟨powerIntervalFromScaled (35187752777/20557977600:ℚ) (31248676226896,31417074051799), powerIntervalFromScaled (1410292628639/822319104000:ℚ) (31379785811412,31549513263356)⟩,⟨powerIntervalFromScaled (1202820784390490141/1000000000000000000:ℚ) (13117586597266,13122952247305), powerIntervalFromScaled (248396064057000247/200000000000000000:ℚ) (13749915404177,13756515678615)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (30903446538148,31068355836978), powerIntervalFromScaled (140312014601/82231910400:ℚ) (31042414850160,31208726217563)⟩,⟨powerIntervalFromScaled (1168297815515690141/1000000000000000000:ℚ) (12568077590790,12572407633209), powerIntervalFromScaled (241580323141140247/200000000000000000:ℚ) (13199091292265,13204613542393)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31131573789/17131648000:ℚ) (35475791942511,35688321164377), powerIntervalFromScaled (748640984621/411159552000:ℚ) (35625257777429,35839393173064)⟩,⟨powerIntervalFromScaled (1625532355951990141/1000000000000000000:ℚ) (20419946235878,20441927967750), powerIntervalFromScaled (334193662251160247/200000000000000000:ℚ) (21264154863109,21288344993858)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (217/256:ℚ) (7032473543164,7044106432611), powerIntervalFromScaled (109/128:ℚ) (7101681734355,7113102058476)⟩ ![
    ⟨⟨powerIntervalFromScaled (1410292628639/822319104000:ℚ) (31379785811412,31549513263356), powerIntervalFromScaled (706537573099/411159552000:ℚ) (31511185438134,31682248077377)⟩,⟨powerIntervalFromScaled (302037793777229989/250000000000000000:ℚ) (13203098780025,13208628749631), powerIntervalFromScaled (311872449687159721/250000000000000000:ℚ) (13839640139983,13846419207572)⟩⟩,
    ⟨⟨powerIntervalFromScaled (140312014601/82231910400:ℚ) (31042414850160,31208726217563), powerIntervalFromScaled (23434776223/13705318400:ℚ) (31181712610331,31349432344876)⟩,⟨powerIntervalFromScaled (293603519745929989/250000000000000000:ℚ) (12664882882954,12669392776902), powerIntervalFromScaled (303552056374634721/250000000000000000:ℚ) (13300483511397,13306201632940)⟩⟩,
    ⟨⟨powerIntervalFromScaled (748640984621/411159552000:ℚ) (35625257777429,35839393173064), powerIntervalFromScaled (375062099153/205579776000:ℚ) (35775055638378,35990803775493)⟩,⟨powerIntervalFromScaled (408174592927654989/250000000000000000:ℚ) (20552365238244,20574689937557), powerIntervalFromScaled (419586342140059721/250000000000000000:ℚ) (21402249655101,21426805907501)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7101681734355,7113102058476), powerIntervalFromScaled (219/256:ℚ) (7171249597173,7182453069966)⟩ ![
    ⟨⟨powerIntervalFromScaled (706537573099/411159552000:ℚ) (31511185438134,31682248077377), powerIntervalFromScaled (1415857663757/822319104000:ℚ) (31642875175672,31815278569617)⟩,⟨powerIntervalFromScaled (606735246783202073/500000000000000000:ℚ) (13288610097090,13294305220840), powerIntervalFromScaled (250597661892044201/200000000000000000:ℚ) (13929371938128,13936330691437)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23434776223/13705318400:ℚ) (31181712610331,31349432344876), powerIntervalFromScaled (5636212003/3289276416:ℚ) (31321339902162,31490474311112)⟩,⟨powerIntervalFromScaled (590261605393052073/500000000000000000:ℚ) (12761811867335,12766502961950), powerIntervalFromScaled (244101576721944201/200000000000000000:ℚ) (13402011106222,13407926530130)⟩⟩,
    ⟨⟨powerIntervalFromScaled (375062099153/205579776000:ℚ) (35775055638378,35990803775493), powerIntervalFromScaled (250535803997/137053184000:ℚ) (35925185604227,36142553058797)⟩,⟨powerIntervalFromScaled (819928756795402073/500000000000000000:ℚ) (20684929970903,20707599306328), powerIntervalFromScaled (337143151675644201/200000000000000000:ℚ) (21540504513870,21565428661021)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (219/256:ℚ) (7171249597173,7182453069966), powerIntervalFromScaled (55/64:ℚ) (7241177345675,7252159662312)⟩ ![
    ⟨⟨powerIntervalFromScaled (1415857663757/822319104000:ℚ) (31642875175672,31815278569617), powerIntervalFromScaled (354660045329/205579776000:ℚ) (31774855092519,31948604815700)⟩,⟨powerIntervalFromScaled (152347340575992259/125000000000000000:ℚ) (13374118791661,13379979895319), powerIntervalFromScaled (1258475835746397963/1000000000000000000:ℚ) (14019108984679,14026248307176)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3289276416:ℚ) (31321339902162,31490474311112), powerIntervalFromScaled (2076499159/1209292800:ℚ) (31461296809004,31631852208292)⟩,⟨powerIntervalFromScaled (148328149657117259/125000000000000000:ℚ) (12858862849548,12863736486551), powerIntervalFromScaled (1226800575005597963/1000000000000000000:ℚ) (13503672339802,13509786489434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (250535803997/137053184000:ℚ) (35925185604227,36142553058797), powerIntervalFromScaled (188272656419/102789888000:ℚ) (36075647753707,36294641109958)⟩,⟨powerIntervalFromScaled (205876220932929759/125000000000000000:ℚ) (20817638754999,20840654386798), powerIntervalFromScaled (1693079465172197963/1000000000000000000:ℚ) (21678917714000,21704211520410)⟩⟩]))

private theorem secondRRRLRRLChecked : secondRRRLRRL.check smallRowParametersB2T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7241177345675,7252159662312), powerIntervalFromScaled (221/256:ℚ) (7311465193068,7322222029962)⟩ ![
    ⟨⟨powerIntervalFromScaled (354660045329/205579776000:ℚ) (31774855092519,31948604815700), powerIntervalFromScaled (11371381591/6578552832:ℚ) (31907125257050,32082226891121)⟩,⟨powerIntervalFromScaled (612037926577557611/500000000000000000:ℚ) (13459623116321,13465651016850), powerIntervalFromScaled (50558094440707037/40000000000000000:ℚ) (14108849475090,14116170241158)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (31461296809004,31631852208292), powerIntervalFromScaled (47166195183/27410636800:ℚ) (31601583414049,31773566128272)⟩,⟨powerIntervalFromScaled (596360012401807611/500000000000000000:ℚ) (12956034144894,12961091658595), powerIntervalFromScaled (49323451389311037/40000000000000000:ℚ) (13605465484842,13611779775972)⟩⟩,
    ⟨⟨powerIntervalFromScaled (188272656419/102789888000:ℚ) (36075647753707,36294641109958), powerIntervalFromScaled (44386696433/24185856000:ℚ) (36226442165414,36447068015811)⟩,⟨powerIntervalFromScaled (827077559636957611/500000000000000000:ℚ) (20950489919507,20973853499544), powerIntervalFromScaled (68017458939467037/40000000000000000:ℚ) (21817487537912,21843152759506)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (221/256:ℚ) (7311465193068,7322222029962), powerIntervalFromScaled (111/128:ℚ) (7382113351720,7392640366591)⟩ ![
    ⟨⟨powerIntervalFromScaled (11371381591/6578552832:ℚ) (31907125257050,32082226891121), powerIntervalFromScaled (712102608217/411159552000:ℚ) (32039685737519,32216144871249)⟩,⟨powerIntervalFromScaled (1229361864204899521/1000000000000000000:ℚ) (13545121332930,13551316838518), powerIntervalFromScaled (317354467191953677/250000000000000000:ℚ) (14198591614113,14206094689069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47166195183/27410636800:ℚ) (31601583414049,31773566128272), powerIntervalFromScaled (70897614143/41115955200:ℚ) (31742199800339,31915616162739)⟩,⟨powerIntervalFromScaled (1198807679904799521/1000000000000000000:ℚ) (13053324078215,13058566795527), powerIntervalFromScaled (309841249479203677/250000000000000000:ℚ) (13707388823569,13713904664394)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44386696433/24185856000:ℚ) (36226442165414,36447068015811), powerIntervalFromScaled (126009508841/68526592000:ℚ) (36377568917806,36599833863038)⟩,⟨powerIntervalFromScaled (1661293555041299521/1000000000000000000:ℚ) (21083481801151,21107194972907), powerIntervalFromScaled (426946691986678677/250000000000000000:ℚ) (21956212275777,21982250659909)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7382113351720,7392640366591), powerIntervalFromScaled (223/256:ℚ) (7453122033163,7463414865101)⟩ ![
    ⟨⟨powerIntervalFromScaled (712102608217/411159552000:ℚ) (32039685737519,32216144871249), powerIntervalFromScaled (1426987733993/822319104000:ℚ) (32172536602067,32350358831320)⟩,⟨powerIntervalFromScaled (1234636742829325331/1000000000000000000:ℚ) (13630611712547,13636975622622), powerIntervalFromScaled (31871808564297183/25000000000000000:ℚ) (14288333615692,14296019855805)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70897614143/41115955200:ℚ) (31742199800339,31915616162739), powerIntervalFromScaled (142091871023/82231910400:ℚ) (31883146050761,32058002403214)⟩,⟨powerIntervalFromScaled (1204888149111325331/1000000000000000000:ℚ) (13150730983812,13156160224260), powerIntervalFromScaled (31140917494032183/25000000000000000:ℚ) (13809440647612,13816159438766)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126009508841/68526592000:ℚ) (36377568917806,36599833863038), powerIntervalFromScaled (757540266731/411159552000:ℚ) (36529028089208,36752938738178)⟩,⟨powerIntervalFromScaled (1668425060858025331/1000000000000000000:ℚ) (21216612744342,21240677142920), powerIntervalFromScaled (42878258331442183/25000000000000000:ℚ) (22095090225447,22121503510909)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (223/256:ℚ) (7453122033163,7463414865101), powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633)⟩ ![
    ⟨⟨powerIntervalFromScaled (1426987733993/822319104000:ℚ) (32172536602067,32350358831320), powerIntervalFromScaled (44680320361/25697472000:ℚ) (32305677918713,32484868846446)⟩,⟨powerIntervalFromScaled (1239900474174944223/1000000000000000000:ℚ) (13716092535343,13722625640597), powerIntervalFromScaled (1280315766086841653/1000000000000000000:ℚ) (14378073702897,14385943955412)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142091871023/82231910400:ℚ) (31883146050761,32058002403214), powerIntervalFromScaled (296642737/171316480:ℚ) (32024422248049,32200724941049)⟩,⟨powerIntervalFromScaled (1210961419044344223/1000000000000000000:ℚ) (13248253205314,13253870281045), powerIntervalFromScaled (1251901375547141653/1000000000000000000:ℚ) (13911619257899,13918542392462)⟩⟩,
    ⟨⟨powerIntervalFromScaled (757540266731/411159552000:ℚ) (36529028089208,36752938738178), powerIntervalFromScaled (23719483763/12848736000:ℚ) (36680819757806,36906382727618)⟩,⟨powerIntervalFromScaled (1675549622889044223/1000000000000000000:ℚ) (21349881101095,21374298353239), powerIntervalFromScaled (1722467154204041653/1000000000000000000:ℚ) (22234119692373,22260909609409)⟩⟩]))

private theorem secondRRRLRRRChecked : secondRRRLRRR.check smallRowParametersB2T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split secondRRRLRRL secondRRRLRRR

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB2T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLRRLChecked secondRRRLRRRChecked

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB2T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB2T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633), powerIntervalFromScaled (225/256:ℚ) (7596221806421,7606033115568)⟩ ![
    ⟨⟨powerIntervalFromScaled (44680320361/25697472000:ℚ) (32305677918713,32484868846446), powerIntervalFromScaled (1432552769111/822319104000:ℚ) (32439109755364,32619674991610)⟩,⟨powerIntervalFromScaled (77822065216363263/62500000000000000:ℚ) (13801562090513,13808265172919), powerIntervalFromScaled (642874061524992781/500000000000000000:ℚ) (14467810107829,14475865210979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (32024422248049,32200724941049), powerIntervalFromScaled (142685156497/82231910400:ℚ) (32166028474787,32343783867434)⟩,⟨powerIntervalFromScaled (76064217274713263/62500000000000000:ℚ) (13345889095578,13351695311372), powerIntervalFromScaled (629079505316192781/500000000000000000:ℚ) (14013922964557,14021051828058)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23719483763/12848736000:ℚ) (36680819757806,36906382727618), powerIntervalFromScaled (253502231367/137053184000:ℚ) (36832944001656,37060165917600)⟩,⟨powerIntervalFromScaled (105166701710694513/62500000000000000:ℚ) (21483285230958,21508056955062), powerIntervalFromScaled (864898607824492781/500000000000000000:ℚ) (22373298989544,22400467259857)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (225/256:ℚ) (7596221806421,7606033115568), powerIntervalFromScaled (113/128:ℚ) (7668313317192,7677877249541)⟩ ![
    ⟨⟨powerIntervalFromScaled (1432552769111/822319104000:ℚ) (32439109755364,32619674991610), powerIntervalFromScaled (143533528667/82231910400:ℚ) (32572832179808,32754777341670)⟩,⟨powerIntervalFromScaled (1250394435982910971/1000000000000000000:ℚ) (13887018676190,13893892509021), powerIntervalFromScaled (1291169397278710251/1000000000000000000:ℚ) (14557541071542,14565781854573)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142685156497/82231910400:ℚ) (32166028474787,32343783867434), powerIntervalFromScaled (71490899617/41115955200:ℚ) (32307964813408,32487179273390)⟩,⟨powerIntervalFromScaled (1223086307925210971/1000000000000000000:ℚ) (13443637016576,13449633669856), powerIntervalFromScaled (1264409590450710251/1000000000000000000:ℚ) (14116350086790,14123686057224)⟩⟩,
    ⟨⟨powerIntervalFromScaled (253502231367/137053184000:ℚ) (36832944001656,37060165917600), powerIntervalFromScaled (380994953893/205579776000:ℚ) (36985400898677,37214288394221)⟩,⟨powerIntervalFromScaled (1689777860612110971/1000000000000000000:ℚ) (21616823500939,21641951307060), powerIntervalFromScaled (1737120502533810251/1000000000000000000:ℚ) (22512626437414,22540174774181)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7668313317192,7677877249541), powerIntervalFromScaled (227/256:ℚ) (7740766188679,7750078309440)⟩ ![
    ⟨⟨powerIntervalFromScaled (143533528667/82231910400:ℚ) (32572832179808,32754777341670), powerIntervalFromScaled (1438117804229/822319104000:ℚ) (32706845259718,32890175971355)⟩,⟨powerIntervalFromScaled (3923826990948627/3125000000000000:ℚ) (13972460599364,13979505947217), powerIntervalFromScaled (162072446583634419/125000000000000000:ℚ) (14647264843954,14655692127138)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71490899617/41115955200:ℚ) (32307964813408,32487179273390), powerIntervalFromScaled (47759480657/27410636800:ℚ) (32450231346191,32630911249777)⟩,⟨powerIntervalFromScaled (3841055938948627/3125000000000000:ℚ) (13541495339297,13547683720143), powerIntervalFromScaled (158831637563909419/125000000000000000:ℚ) (14218898952788,14226443400624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (380994953893/205579776000:ℚ) (36985400898677,37214288394221), powerIntervalFromScaled (763473121471/411159552000:ℚ) (37138190526654,37368750243428)⟩,⟨powerIntervalFromScaled (10605509431190379/6250000000000000:ℚ) (21750494285439,21775979775306), powerIntervalFromScaled (218054624984546919/125000000000000000:ℚ) (22652100363818,22680030471696)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (227/256:ℚ) (7740766188679,7750078309440), powerIntervalFromScaled (57/64:ℚ) (7813580628345,7822636484416)⟩ ![
    ⟨⟨powerIntervalFromScaled (1438117804229/822319104000:ℚ) (32706845259718,32890175971355), powerIntervalFromScaled (360225080447/205579776000:ℚ) (32841149062652,33025870955269)⟩,⟨powerIntervalFromScaled (9850340877036657/7812500000000000:ℚ) (14057886175803,14065103794614), powerIntervalFromScaled (1301978633195757849/1000000000000000000:ℚ) (14736979683770,14745594278430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47759480657/27410636800:ℚ) (32450231346191,32630911249777), powerIntervalFromScaled (35893771177/20557977600:ℚ) (32592828155269,32774979887288)⟩,⟨powerIntervalFromScaled (38599445028374753/31250000000000000:ℚ) (13639462443633,13645843834789), powerIntervalFromScaled (1276889526397657849/1000000000000000000:ℚ) (14321567899619,14329322187808)⟩⟩,
    ⟨⟨powerIntervalFromScaled (763473121471/411159552000:ℚ) (37138190526654,37368750243428), powerIntervalFromScaled (63746361263/34263296000:ℚ) (37291312963240,37523551551027)⟩,⟨powerIntervalFromScaled (13312329366830407/7812500000000000:ℚ) (21884295966177,21910140733206), powerIntervalFromScaled (1751746692771557849/1000000000000000000:ℚ) (22791719103925,22820032679064)⟩⟩]))

private theorem secondRRRRLLLChecked : secondRRRRLLL.check smallRowParametersB2T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7813580628345,7822636484416), powerIntervalFromScaled (229/256:ℚ) (7886756842862,7895551962888)⟩ ![
    ⟨⟨powerIntervalFromScaled (360225080447/205579776000:ℚ) (32841149062652,33025870955269), powerIntervalFromScaled (1443682839347/822319104000:ℚ) (32975743656052,33161862367892)⟩,⟨powerIntervalFromScaled (158256425870285391/125000000000000000:ℚ) (14143293729967,14150684367035), powerIntervalFromScaled (261473312582272539/200000000000000000:ℚ) (14826683858410,14835486566934)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (32592828155269,32774979887288), powerIntervalFromScaled (28774345489/16446382080:ℚ) (32735755322622,32919385276456)⟩,⟨powerIntervalFromScaled (155152414527997891/125000000000000000:ℚ) (13737536718294,13744112395179), powerIntervalFromScaled (256623770753552539/200000000000000000:ℚ) (14424355273137,14432320757124)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63746361263/34263296000:ℚ) (37291312963240,37523551551027), powerIntervalFromScaled (766439548841/411159552000:ℚ) (37444768285957,37678692402677)⟩,⟨powerIntervalFromScaled (213883474627635391/125000000000000000:ℚ) (22018226932127,22044432561431), powerIntervalFromScaled (351809913277972539/200000000000000000:ℚ) (22931481000154,22960179730210)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (229/256:ℚ) (7886756842862,7895551962888), powerIntervalFromScaled (115/128:ℚ) (7960295038112,7968824932549)⟩ ![
    ⟨⟨powerIntervalFromScaled (1443682839347/822319104000:ℚ) (32975743656052,33161862367892), powerIntervalFromScaled (723232678453/411159552000:ℚ) (33110629107246,33298150283577)⟩,⟨powerIntervalFromScaled (1271247946786581819/1000000000000000000:ℚ) (14228681594936,14236245988940), powerIntervalFromScaled (656371672972497561/500000000000000000:ℚ) (14916375643916,14925367259780)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28774345489/16446382080:ℚ) (32735755322622,32919385276456), powerIntervalFromScaled (24028061697/13705318400:ℚ) (32879012930084,33064127507647)⟩,⟨powerIntervalFromScaled (1247249113443581819/1000000000000000000:ℚ) (13835716560689,13842487791412), powerIntervalFromScaled (644670534175997561/500000000000000000:ℚ) (14527259427869,14535437455600)⟩⟩,
    ⟨⟨powerIntervalFromScaled (766439548841/411159552000:ℚ) (37444768285957,37678692402677), powerIntervalFromScaled (383961381263/205579776000:ℚ) (37598556572191,37834172883891)⟩,⟨powerIntervalFromScaled (1718150409777081819/1000000000000000000:ℚ) (22152285579450,22178853647853), powerIntervalFromScaled (883172802988197561/500000000000000000:ℚ) (23071384402107,23100469966250)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7960295038112,7968824932549), powerIntervalFromScaled (231/256:ℚ) (8034195419197,8042455580371)⟩ ![
    ⟨⟨powerIntervalFromScaled (723232678453/411159552000:ℚ) (33110629107246,33298150283577), powerIntervalFromScaled (289849574893/164463820800:ℚ) (33245805483449,33434734776554)⟩,⟨powerIntervalFromScaled (1276433237381742701/1000000000000000000:ℚ) (14314048112328,14321786993350), powerIntervalFromScaled (41190905203204621/31250000000000000:ℚ) (15006053324891,15015234632676)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24028061697/13705318400:ℚ) (32879012930084,33064127507647), powerIntervalFromScaled (144465012919/82231910400:ℚ) (33022601059339,33209206671071)⟩,⟨powerIntervalFromScaled (1253271619665542701/1000000000000000000:ℚ) (13934000376851,13940968422216), powerIntervalFromScaled (20243064936785123/15625000000000000:ℚ) (14630278726942,14638670638875)⟩⟩,
    ⟨⟨powerIntervalFromScaled (383961381263/205579776000:ℚ) (37598556572191,37834172883891), powerIntervalFromScaled (256468658737/137053184000:ℚ) (37752677899200,37989993080041)⟩,⟨powerIntervalFromScaled (1725225983876242701/1000000000000000000:ℚ) (22286470311424,22313402387471), powerIntervalFromScaled (6928260925200187/3906250000000000:ℚ) (23211427666517,23240901735444)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (231/256:ℚ) (8034195419197,8042455580371), powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615)⟩ ![
    ⟨⟨powerIntervalFromScaled (289849574893/164463820800:ℚ) (33245805483449,33434734776554), powerIntervalFromScaled (10676694059/6046464000:ℚ) (33381272851761,33571615920928)⟩,⟨powerIntervalFromScaled (256321452892959813/200000000000000000:ℚ) (14399391632225,14407305721766), powerIntervalFromScaled (1323463408865373507/1000000000000000000:ℚ) (15095715194415,15105086969826)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144465012919/82231910400:ℚ) (33022601059339,33209206671071), powerIntervalFromScaled (18095206957/10278988800:ℚ) (33166519791924,33354622856771)⟩,⟨powerIntervalFromScaled (251857364410759813/200000000000000000:ℚ) (14032386581317,14039552694838), powerIntervalFromScaled (1301764102449673507/1000000000000000000:ℚ) (14733411541962,14742018671081)⟩⟩,
    ⟨⟨powerIntervalFromScaled (256468658737/137053184000:ℚ) (37752677899200,37989993080041), powerIntervalFromScaled (96361148737/51394944000:ℚ) (37907132344108,38146153076354)⟩,⟨powerIntervalFromScaled (346458901207979813/200000000000000000:ℚ) (22420779538377,22448077182349), powerIntervalFromScaled (1780917124407973507/1000000000000000000:ℚ) (23351609157172,23381473393115)⟩⟩]))

private theorem secondRRRRLLRChecked : secondRRRRLLR.check smallRowParametersB2T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRRLL : SmallRowFastTree := .split secondRRRRLLL secondRRRRLLR

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB2T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLLChecked secondRRRRLLRChecked

private def secondRRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615), powerIntervalFromScaled (233/256:ℚ) (8183083555420,8190790654831)⟩ ![
    ⟨⟨powerIntervalFromScaled (10676694059/6046464000:ℚ) (33381272851761,33571615920928), powerIntervalFromScaled (1454812909583/822319104000:ℚ) (33517031279170,33708793790679)⟩,⟨powerIntervalFromScaled (1286770013821462961/1000000000000000000:ℚ) (14484710513097,14492800524099), powerIntervalFromScaled (1328806657389382257/1000000000000000000:ℚ) (15185359553963,15194922563851)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (33166519791924,33354622856771), powerIntervalFromScaled (48352766131/27410636800:ℚ) (33310769209227,33500376154632)⟩,⟨powerIntervalFromScaled (1265294707837762961/1000000000000000000:ℚ) (14130873597053,14138239024963), powerIntervalFromScaled (1307964893784682257/1000000000000000000:ℚ) (14836656252939,14845479924757)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96361148737/51394944000:ℚ) (37907132344108,38146153076354), powerIntervalFromScaled (772372403581/411159552000:ℚ) (38061919983910,38302652957916)⟩,⟨powerIntervalFromScaled (1739355963056162961/1000000000000000000:ℚ) (22555211677631,22582876441551), powerIntervalFromScaled (1788192574113082257/1000000000000000000:ℚ) (23491927244850,23522183301589)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (233/256:ℚ) (8183083555420,8190790654831), powerIntervalFromScaled (117/128:ℚ) (8258071716916,8265495451868)⟩ ![
    ⟨⟨powerIntervalFromScaled (1454812909583/822319104000:ℚ) (33517031279170,33708793790679), powerIntervalFromScaled (728797713571/411159552000:ℚ) (33653080832548,33846268459667)⟩,⟨powerIntervalFromScaled (322980367826324377/250000000000000000:ℚ) (14570003121728,14578269758596), powerIntervalFromScaled (66706934825277101/50000000000000000:ℚ) (15274984713358,15284739715734)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48352766131/27410636800:ℚ) (33310769209227,33500376154632), powerIntervalFromScaled (14535494113/8223191040:ℚ) (33455349392492,33646466654380)⟩,⟨powerIntervalFromScaled (317823816077749377/250000000000000000:ℚ) (14229459855348,14237025836611), powerIntervalFromScaled (65707925798842101/50000000000000000:ℚ) (14940011248195,14949052780770)⟩⟩,
    ⟨⟨powerIntervalFromScaled (772372403581/411159552000:ℚ) (38061919983910,38302652957916), powerIntervalFromScaled (128975936211/68526592000:ℚ) (38217040895470,38459492809668)⟩,⟨powerIntervalFromScaled (436602585444824377/250000000000000000:ℚ) (22689765153431,22717798581081), powerIntervalFromScaled (89773056575282101/50000000000000000:ℚ) (23632380307263,23663029830137)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8258071716916,8265495451868), powerIntervalFromScaled (235/256:ℚ) (8333422876976,8340558667877)⟩ ![
    ⟨⟨powerIntervalFromScaled (728797713571/411159552000:ℚ) (33653080832548,33846268459667), powerIntervalFromScaled (1460377944701/822319104000:ℚ) (33789421578659,33984040001627)⟩,⟨powerIntervalFromScaled (1297061622836978587/1000000000000000000:ℚ) (14655267833141,14663711791761), powerIntervalFromScaled (334864877679449899/250000000000000000:ℚ) (15364588990668,15374536734728)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (33455349392492,33646466654380), powerIntervalFromScaled (145651583867/82231910400:ℚ) (33600260422815,33792894445578)⟩,⟨powerIntervalFromScaled (1277288478831378587/1000000000000000000:ℚ) (14328143795739,14335911562060), powerIntervalFromScaled (330086238778224899/250000000000000000:ℚ) (15043474924259,15052735628201)⟩⟩,
    ⟨⟨powerIntervalFromScaled (128975936211/68526592000:ℚ) (38217040895470,38459492809668), powerIntervalFromScaled (775338830951/411159552000:ℚ) (38372495155523,38616672716411)⟩,⟨powerIntervalFromScaled (1753457629129178587/1000000000000000000:ℚ) (22824438396884,22852842023818), powerIntervalFromScaled (450680695549049899/250000000000000000:ℚ) (23772966728985,23804011354904)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (235/256:ℚ) (8333422876976,8340558667877), powerIntervalFromScaled (59/64:ℚ) (8409137236893,8415980486319)⟩ ![
    ⟨⟨powerIntervalFromScaled (1460377944701/822319104000:ℚ) (33789421578659,33984040001627), powerIntervalFromScaled (73158023113/41115955200:ℚ) (33926053584152,34122108490171)⟩,⟨powerIntervalFromScaled (1302190454404192689/1000000000000000000:ℚ) (14740503030536,14749124998294), powerIntervalFromScaled (84048067787712091/62500000000000000:ℚ) (15454170712156,15464311938295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (145651583867/82231910400:ℚ) (33600260422815,33792894445578), powerIntervalFromScaled (12162352217/6852659200:ℚ) (33745502381147,33939659617634)⟩,⟨powerIntervalFromScaled (1283274338819792689/1000000000000000000:ℚ) (14426923865902,14434894641739), powerIntervalFromScaled (82907762334355841/62500000000000000:ℚ) (15147045685803,15156526864284)⟩⟩,
    ⟨⟨powerIntervalFromScaled (775338830951/411159552000:ℚ) (38372495155523,38616672716411), powerIntervalFromScaled (194205511159/102789888000:ℚ) (38528282840674,38774192762805)⟩,⟨powerIntervalFromScaled (1760497812090592689/1000000000000000000:ℚ) (22959229845901,22988005199452), powerIntervalFromScaled (113123594491674591/62500000000000000:ℚ) (23913684901407,23945126258860)⟩⟩]))

private theorem secondRRRRLRLChecked : secondRRRRLRL.check smallRowParametersB2T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8409137236893,8415980486319), powerIntervalFromScaled (237/256:ℚ) (8485214997215,8491761089968)⟩ ![
    ⟨⟨powerIntervalFromScaled (73158023113/41115955200:ℚ) (33926053584152,34122108490171), powerIntervalFromScaled (1465942979819/822319104000:ℚ) (34062976915564,34260473998791)⟩,⟨powerIntervalFromScaled (81706747003787413/62500000000000000:ℚ) (14825707105209,14834507761013), powerIntervalFromScaled (1350067402811913283/1000000000000000000:ℚ) (15543728212202,15554063652038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (33745502381147,33939659617634), powerIntervalFromScaled (8602639373/4837171200:ℚ) (33891075348295,34086762259796)⟩,⟨powerIntervalFromScaled (80578301985006163/62500000000000000:ℚ) (14525798521581,14533973524155), powerIntervalFromScaled (1332696228912413283/1000000000000000000:ℚ) (15250721945536,15260424894301)⟩⟩,
    ⟨⟨powerIntervalFromScaled (194205511159/102789888000:ℚ) (38528282840674,38774192762805), powerIntervalFromScaled (259435086107/137053184000:ℚ) (38684404027398,38932053033367)⟩,⟨powerIntervalFromScaled (110470679857049913/62500000000000000:ℚ) (23094137945131,23123286544428), powerIntervalFromScaled (1817225306269513283/1000000000000000000:ℚ) (24054533222658,24086372931725)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (237/256:ℚ) (8485214997215,8491761089968), powerIntervalFromScaled (119/128:ℚ) (8561656357754,8567900660919)⟩ ![
    ⟨⟨powerIntervalFromScaled (1465942979819/822319104000:ℚ) (34062976915564,34260473998791), powerIntervalFromScaled (734362748689/411159552000:ℚ) (34200191639324,34399136600857)⟩,⟨powerIntervalFromScaled (1312414101925225289/1000000000000000000:ℚ) (14910878456484,14919858470785), powerIntervalFromScaled (271070890012952333/200000000000000000:ℚ) (15633259833241,15643790209631)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/4837171200:ℚ) (33891075348295,34086762259796), powerIntervalFromScaled (73270756039/41115955200:ℚ) (34036979404921,34234202461152)⟩,⟨powerIntervalFromScaled (1295223945198325289/1000000000000000000:ℚ) (14624766226493,14633146665802), powerIntervalFromScaled (267772207218852333/200000000000000000:ℚ) (15354502124121,15364428131500)⟩⟩,
    ⟨⟨powerIntervalFromScaled (259435086107/137053184000:ℚ) (38684404027398,38932053033367), powerIntervalFromScaled (22934955059/12092928000:ℚ) (38840858792045,39090253612476)⟩,⟨powerIntervalFromScaled (1774556813108625289/1000000000000000000:ℚ) (23229161145901,23258684501877), powerIntervalFromScaled (364893230245332333/200000000000000000:ℚ) (24195510097560,24227749769925)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8561656357754,8567900660919), powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734)⟩ ![
    ⟨⟨powerIntervalFromScaled (734362748689/411159552000:ℚ) (34200191639324,34399136600857), powerIntervalFromScaled (92143158281/51394944000:ℚ) (34475495529036,34677353378199)⟩,⟨powerIntervalFromScaled (654420842419363277/500000000000000000:ℚ) (14851273618823,14860128036570), powerIntervalFromScaled (687277956006169587/500000000000000000:ℚ) (15959798039412,15971045915119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (34036979404921,34234202461152), powerIntervalFromScaled (9195924847/5139494400:ℚ) (34329781108533,34530095897028)⟩,⟨powerIntervalFromScaled (646260230699213277/500000000000000000:ℚ) (14579930970725,14588218215483), powerIntervalFromScaled (679915081947619587/500000000000000000:ℚ) (15709180503328,15719876788190)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22934955059/12092928000:ℚ) (38840858792045,39090253612476), powerIntervalFromScaled (16307393737/8565824000:ℚ) (39154769359855,39407676033151)⟩,⟨powerIntervalFromScaled (886454200055413277/500000000000000000:ℚ) (23197459657204,23226894918948), powerIntervalFromScaled (923794088753769587/500000000000000000:ℚ) (24647445967347,24680976153155)⟩⟩])

private theorem secondRRRRLRRChecked : secondRRRRLRR.check smallRowParametersB2T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split secondRRRRLRL secondRRRRLRR

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB2T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRRLRLChecked secondRRRRLRRChecked

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB2T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734), powerIntervalFromScaled (121/128:ℚ) (8871061772782,8876052236118)⟩ ![
    ⟨⟨powerIntervalFromScaled (92143158281/51394944000:ℚ) (34475495529036,34677353378199), powerIntervalFromScaled (739927783807/411159552000:ℚ) (34751965782494,34956759406740)⟩,⟨powerIntervalFromScaled (659458009144404629/500000000000000000:ℚ) (15019556743066,15028766684369), powerIntervalFromScaled (1385132985077143939/1000000000000000000:ℚ) (16140589503731,16152238984245)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (34329781108533,34530095897028), powerIntervalFromScaled (24621347171/13705318400:ℚ) (34623908134409,34827340634853)⟩,⟨powerIntervalFromScaled (652172288119254629/500000000000000000:ℚ) (14776349084614,14785046137515), powerIntervalFromScaled (1372191107888443939/1000000000000000000:ℚ) (15919466071822,15930624776057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16307393737/8565824000:ℚ) (39154769359855,39407676033151), powerIntervalFromScaled (392860663373/205579776000:ℚ) (39470015152338,39726460697069)⟩,⟨powerIntervalFromScaled (893421700685354629/500000000000000000:ℚ) (23465886121326,23496069365522), powerIntervalFromScaled (1862103114110043939/1000000000000000000:ℚ) (24932512145272,24966862800356)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8871061772782,8876052236118), powerIntervalFromScaled (61/64:ℚ) (9027951223397,9032286512877)⟩ ![
    ⟨⟨powerIntervalFromScaled (739927783807/411159552000:ℚ) (34751965782494,34956759406740), powerIntervalFromScaled (371355150683/205579776000:ℚ) (35029602927146,35237355269107)⟩,⟨powerIntervalFromScaled (1328944660478773587/1000000000000000000:ℚ) (15187677094902,15197245059318), powerIntervalFromScaled (697832380927923321/500000000000000000:ℚ) (16321251881061,16333305735034)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (34623908134409,34827340634853), powerIntervalFromScaled (1483213685/822319104:ℚ) (34919361122703,35125937381733)⟩,⟨powerIntervalFromScaled (1316138895670273587/1000000000000000000:ℚ) (14973106823208,14982218346152), powerIntervalFromScaled (692261486559223321/500000000000000000:ℚ) (16130145041091,16141771237009)⟩⟩,
    ⟨⟨powerIntervalFromScaled (392860663373/205579776000:ℚ) (39470015152338,39726460697069), powerIntervalFromScaled (197171938529/102789888000:ℚ) (39786596775701,40046608274255)⟩,⟨powerIntervalFromScaled (1800749597463173587/1000000000000000000:ℚ) (23734739282143,23765676349240), powerIntervalFromScaled (938295031185323321/500000000000000000:ℚ) (25218070770945,25253248251531)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9027951223397,9032286512877), powerIntervalFromScaled (123/128:ℚ) (9186300588151,9189961682435)⟩ ![
    ⟨⟨powerIntervalFromScaled (371355150683/205579776000:ℚ) (35029602927146,35237355269107), powerIntervalFromScaled (29819712757/16446382080:ℚ) (35308407488699,35519141546025)⟩,⟨powerIntervalFromScaled (267785500749617497/200000000000000000:ℚ) (15355622284947,15365550705721), powerIntervalFromScaled (1406151123091243707/1000000000000000000:ℚ) (16501772243202,16514233169757)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (34919361122703,35125937381733), powerIntervalFromScaled (74457326987/41115955200:ℚ) (35216140711307,35425886842309)⟩,⟨powerIntervalFromScaled (265580664660757497/200000000000000000:ℚ) (15170192295145,15179722893067), powerIntervalFromScaled (1396825652719643707/1000000000000000000:ℚ) (16341205113340,16353303814118)⟩⟩,
    ⟨⟨powerIntervalFromScaled (197171938529/102789888000:ℚ) (39786596775701,40046608274255), powerIntervalFromScaled (131942363581/68526592000:ℚ) (40104514834141,40368119432539)⟩,⟨powerIntervalFromScaled (362925377720717497/200000000000000000:ℚ) (24004007094597,24035703760350), powerIntervalFromScaled (1891048911742643707/1000000000000000000:ℚ) (25504109359871,25540119955255)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9186300588151,9189961682435), powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992)⟩ ![
    ⟨⟨powerIntervalFromScaled (29819712757/16446382080:ℚ) (35308407488699,35519141546025), powerIntervalFromScaled (187068834121/102789888000:ℚ) (35588379991129,35802118816327)⟩,⟨powerIntervalFromScaled (42152013794220911/31250000000000000:ℚ) (15523380044652,15533671289031), powerIntervalFromScaled (1416591950607499881/1000000000000000000:ℚ) (16682137782985,16695008412027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (35216140711307,35425886842309), powerIntervalFromScaled (6229497477/3426329600:ℚ) (35514247535872,35727189718771)⟩,⟨powerIntervalFromScaled (41863680114870911/31250000000000000:ℚ) (15367593727241,15377547948287), powerIntervalFromScaled (1409099040851899881/1000000000000000000:ℚ) (16552634108464,16565210268303)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131942363581/68526592000:ℚ) (40104514834141,40368119432539), powerIntervalFromScaled (99327576107/51394944000:ℚ) (40423769929858,40690994837570)⟩,⟨powerIntervalFromScaled (57139849248727161/31250000000000000:ℚ) (24273677613750,24306139589410), powerIntervalFromScaled (1905479552731799881/1000000000000000000:ℚ) (25790615527883,25827465460605)⟩⟩]))

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB2T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992), powerIntervalFromScaled (125/128:ℚ) (9507385249719,9509640338679)⟩ ![
    ⟨⟨powerIntervalFromScaled (187068834121/102789888000:ℚ) (35588379991129,35802118816327), powerIntervalFromScaled (751057854043/411159552000:ℚ) (35869520956695,36086287656972)⟩,⟨powerIntervalFromScaled (1358755367760407849/1000000000000000000:ℚ) (15690938224362,15701594593924), powerIntervalFromScaled (713493563646275983/500000000000000000:ℚ) (16862335812381,16875618704906)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (35514247535872,35727189718771), powerIntervalFromScaled (75050612461/41115955200:ℚ) (35813682229826,36029846710882)⟩,⟨powerIntervalFromScaled (1351342122234707849/1000000000000000000:ℚ) (15565299462114,15575681797825), powerIntervalFromScaled (710671516341775983/500000000000000000:ℚ) (16764419961719,16777478476022)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99327576107/51394944000:ℚ) (40423769929858,40690994837570), powerIntervalFromScaled (398793518113/205579776000:ℚ) (40744362663070,41015235152827)⟩,⟨powerIntervalFromScaled (1842294361633307849/1000000000000000000:ℚ) (24543738993091,24576971925598), powerIntervalFromScaled (959940938439025983/500000000000000000:ℚ) (26077576989464,26115272415488)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9507385249719,9509640338679), powerIntervalFromScaled (63/64:ℚ) (9670123614204,9671646619714)⟩ ![
    ⟨⟨powerIntervalFromScaled (751057854043/411159552000:ℚ) (35869520956695,36086287656972), powerIntervalFromScaled (376920185801/205579776000:ℚ) (36151830905949,36371648643053)⟩,⟨powerIntervalFromScaled (684300089005485967/500000000000000000:ℚ) (15858284791445,15869308522420), powerIntervalFromScaled (1437336537079738089/1000000000000000000:ℚ) (17042353760638,17056051409052)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (35813682229826,36029846710882), powerIntervalFromScaled (37673627599/20557977600:ℚ) (36114445424388,36333858515992)⟩,⟨powerIntervalFromScaled (681508152662035967/500000000000000000:ℚ) (15763297955887,15774112841379), powerIntervalFromScaled (1433557524373638089/1000000000000000000:ℚ) (16976550721471,16990096427004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (398793518113/205579776000:ℚ) (40744362663070,41015235152827), powerIntervalFromScaled (66712788633/34263296000:ℚ) (41066293632027,41340841039641)⟩,⟨powerIntervalFromScaled (928042174324235967/500000000000000000:ℚ) (24814179482893,24848188955067), powerIntervalFromScaled (1934255776738538089/1000000000000000000:ℚ) (26364981556134,26403528565025)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9670123614204,9671646619714), powerIntervalFromScaled (127/128:ℚ) (9834328028494,9835099382546)⟩ ![
    ⟨⟨powerIntervalFromScaled (376920185801/205579776000:ℚ) (36151830905949,36371648643053), powerIntervalFromScaled (756622889161/411159552000:ℚ) (36435310357748,36658202347814)⟩,⟨powerIntervalFromScaled (689199384162285063/500000000000000000:ℚ) (16025407828477,16036801092072), powerIntervalFromScaled (361910016232807281/250000000000000000:ℚ) (17222179172503,17236294000932)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (36114445424388,36333858515992), powerIntervalFromScaled (296642737/161239040:ℚ) (36416537748585,36639225829058)⟩,⟨powerIntervalFromScaled (687330110084235063/500000000000000000:ℚ) (15961577775963,15972829590107), powerIntervalFromScaled (361435603263907281/250000000000000000:ℚ) (17189014547018,17203052222083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66712788633/34263296000:ℚ) (41066293632027,41340841039641), powerIntervalFromScaled (401759945483/205579776000:ℚ) (41389563433022,41667813157205)⟩,⟨powerIntervalFromScaled (934922520466185063/500000000000000000:ℚ) (25084987428625,25119778959359), powerIntervalFromScaled (487150286467582281/250000000000000000:ℚ) (26652817134865,26692221749967)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9834328028494,9835099382546), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (756622889161/411159552000:ℚ) (36435310357748,36658202347814), powerIntervalFromScaled (296642737/160609200:ℚ) (36719959829268,36945949342661)⟩,⟨powerIntervalFromScaled (694075517887287231/500000000000000000:ℚ) (16192295531474,16204060434200), powerIntervalFromScaled (728948798410430057/500000000000000000:ℚ) (17401799706478,17416334071083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (36416537748585,36639225829058), powerIntervalFromScaled (296642737/160609200:ℚ) (36719959829268,36945949342661)⟩,⟨powerIntervalFromScaled (693136887429137231/500000000000000000:ℚ) (16160127598873,16171820664477), powerIntervalFromScaled (728948798410430057/500000000000000000:ℚ) (17401799706478,17416334071083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (401759945483/205579776000:ℚ) (41389563433022,41667813157205), powerIntervalFromScaled (3150337181/1606092000:ℚ) (41714172660409,41996152162590)⟩,⟨powerIntervalFromScaled (941788171650987231/500000000000000000:ℚ) (25356151269393,25391730313846), powerIntervalFromScaled (981458939406880057/500000000000000000:ℚ) (26941071726545,26981339905161)⟩⟩]))

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB2T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB2T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB2T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB2T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB2T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB2T2Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB2T2Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB2T2Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB2T2Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB2T2Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB2T2Pack4Fast.wy smallRowParametersB2T2Pack4Fast.wz smallRowParametersB2T2Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB2T3Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(78/25:ℚ), (313/100:ℚ)⟩ : RatInterval),⟨![(649651937/803046000:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)],![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)]⟩,(6214050273129/8000000000000:ℚ),(3333514273129/8000000000000:ℚ),(200507/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (433023365904,439453256137), powerIntervalFromScaled (12240313/401523000:ℚ) (5903300134,6112995039)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (280297255306294931/500000000000000000:ℚ) (4266649555818,4272121560172)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (98927592611,101094864832), powerIntervalFromScaled (559686231/4282912000:ℚ) (131074332492,133769036814)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (263379335741044931/500000000000000000:ℚ) (3893108027391,3898638419910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (98927592611,101094864832), powerIntervalFromScaled (232871063/1606092000:ℚ) (163555471513,166744541675)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (263379335741044931/500000000000000000:ℚ) (3893108027391,3898638419910)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/401523000:ℚ) (5903300134,6112995039), powerIntervalFromScaled (232871063/803046000:ℚ) (715910889140,724828426293)⟩,⟨powerIntervalFromScaled (110601489136501279/250000000000000000:ℚ) (3011309425037,3016752830555), powerIntervalFromScaled (217367505739867783/250000000000000000:ℚ) (8139563749878,8142085383105)⟩⟩,
    ⟨⟨powerIntervalFromScaled (559686231/4282912000:ℚ) (131074332492,133769036814), powerIntervalFromScaled (2414697937/6424368000:ℚ) (1243996085809,1256228638431)⟩,⟨powerIntervalFromScaled (97316483833051279/250000000000000000:ℚ) (2494401737683,2499619006217), powerIntervalFromScaled (214238229930917783/250000000000000000:ℚ) (7967698440467,7970422778736)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/1606092000:ℚ) (163555471513,166744541675), powerIntervalFromScaled (649651937/1606092000:ℚ) (1454517594598,1467742520344)⟩,⟨powerIntervalFromScaled (92028636785226279/250000000000000000:ℚ) (2297512965426,2302603291696), powerIntervalFromScaled (213426201455392783/250000000000000000:ℚ) (7923292891584,7926068702571)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB2T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (715910889140,724828426293), powerIntervalFromScaled (1139874689/3212184000:ℚ) (1100577834244,1112039451530)⟩,⟨powerIntervalFromScaled (189266112978376071/250000000000000000:ℚ) (6639265707318,6643358901804), powerIntervalFromScaled (862245703502718553/1000000000000000000:ℚ) (8040227206670,8042866674186)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2414697937/6424368000:ℚ) (1243996085809,1256228638431), powerIntervalFromScaled (22467920677/51394944000:ℚ) (1716202350727,1730462003142)⟩,⟨powerIntervalFromScaled (173805549188076071/250000000000000000:ℚ) (5856708968417,5861425750644), powerIntervalFromScaled (809437183835818553/1000000000000000000:ℚ) (7326108000591,7329538817925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1454517594598,1467742520344), powerIntervalFromScaled (1507694311/3212184000:ℚ) (1996744228303,2011904254117)⟩,⟨powerIntervalFromScaled (166769492913701071/250000000000000000:ℚ) (5511134793572,5516078044220), powerIntervalFromScaled (788385032956918553/1000000000000000000:ℚ) (7047418387195,7051130178895)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610), powerIntervalFromScaled (13/32:ℚ) (1468012949623,1481296350485)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139874689/3212184000:ℚ) (1100577834244,1112039451530), powerIntervalFromScaled (497627963/1284873600:ℚ) (1325972476619,1338610002163)⟩,⟨powerIntervalFromScaled (79836660703929091/100000000000000000:ℚ) (7179123146477,7182704179118), powerIntervalFromScaled (852085864259563913/1000000000000000000:ℚ) (7901189773703,7903991066232)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22467920677/51394944000:ℚ) (1716202350727,1730462003142), powerIntervalFromScaled (9617235707/20557977600:ℚ) (1982662656519,1997782148062)⟩,⟨powerIntervalFromScaled (73244939244939091/100000000000000000:ℚ) (6324023615903,6328385679668), powerIntervalFromScaled (790523412611263913/1000000000000000000:ℚ) (7075568026261,7079252179020)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1507694311/3212184000:ℚ) (1996744228303,2011904254117), powerIntervalFromScaled (3223779059/6424368000:ℚ) (2302179864374,2318109263754)⟩,⟨powerIntervalFromScaled (70041668088019091/100000000000000000:ℚ) (5921223092407,5925894143499), powerIntervalFromScaled (762469224853663913/1000000000000000000:ℚ) (6709139303730,6713169817886)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1468012949623,1481296350485), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (497627963/1284873600:ℚ) (1325972476619,1338610002163), powerIntervalFromScaled (674132563/1606092000:ℚ) (1573752774488,1587474507535)⟩,⟨powerIntervalFromScaled (160379648219731407/200000000000000000:ℚ) (7225909153158,7229442857950), powerIntervalFromScaled (171099134761559081/200000000000000000:ℚ) (7947766332076,7950513820794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9617235707/20557977600:ℚ) (1982662656519,1997782148062), powerIntervalFromScaled (4269709643/8565824000:ℚ) (2269604513241,2285461419610)⟩,⟨powerIntervalFromScaled (146419909978231407/200000000000000000:ℚ) (6319578753685,6323944442251), powerIntervalFromScaled (157965331163559081/200000000000000000:ℚ) (7066391966848,7070085147720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3223779059/6424368000:ℚ) (2302179864374,2318109263754), powerIntervalFromScaled (429021187/803046000:ℚ) (2630768390646,2647312631666)⟩,⟨powerIntervalFromScaled (139182885737111407/200000000000000000:ℚ) (5865293217967,5870003976588), powerIntervalFromScaled (151574987006459081/200000000000000000:ℚ) (6649728786762,6653812665408)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB2T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (11/32:ℚ) (1028482640073,1039524042953)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/1606092000:ℚ) (1573752774488,1587474507535), powerIntervalFromScaled (2904920689/6424368000:ℚ) (1844154242151,1858849389986)⟩,⟨powerIntervalFromScaled (800832036679483611/1000000000000000000:ℚ) (7211774140359,7215322192007), powerIntervalFromScaled (854333763712807863/1000000000000000000:ℚ) (7931885276695,7934651156936)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4269709643/8565824000:ℚ) (2269604513241,2285461419610), powerIntervalFromScaled (3199226641/6046464000:ℚ) (2577197682006,2593655535238)⟩,⟨powerIntervalFromScaled (727351422154283611/1000000000000000000:ℚ) (6259351433812,6263765773258), powerIntervalFromScaled (784748589837507863/1000000000000000000:ℚ) (6999630907872,7003389232681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/803046000:ℚ) (2630768390646,2647312631666), powerIntervalFromScaled (3640559933/6424368000:ℚ) (2982699218642,2999687978952)⟩,⟨powerIntervalFromScaled (686748177782883611/1000000000000000000:ℚ) (5751951452140,5756740210508), powerIntervalFromScaled (748632202097007863/1000000000000000000:ℚ) (6530721965855,6534910332847)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1028482640073,1039524042953), powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507)⟩ ![
    ⟨⟨powerIntervalFromScaled (2904920689/6424368000:ℚ) (1844154242151,1858849389986), powerIntervalFromScaled (1556655563/3212184000:ℚ) (2137397030743,2152936797098)⟩,⟨powerIntervalFromScaled (795170233490433143/1000000000000000000:ℚ) (7136862636628,7140486025307), powerIntervalFromScaled (2651883918897653/3125000000000000:ℚ) (7853704010572,7856559732341)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3199226641/6046464000:ℚ) (2577197682006,2593655535238), powerIntervalFromScaled (28768595039/51394944000:ℚ) (2905603063502,2922511993972)⟩,⟨powerIntervalFromScaled (718212713803033143/1000000000000000000:ℚ) (6143953808472,6148458923300), powerIntervalFromScaled (4845615687885931/6250000000000000:ℚ) (6875933397547,6879809886743)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3640559933/6424368000:ℚ) (2982699218642,2999687978952), powerIntervalFromScaled (384895037/642436800:ℚ) (3358151994784,3375399875445)⟩,⟨powerIntervalFromScaled (672923925655733143/1000000000000000000:ℚ) (5582360027815,5587259202591), powerIntervalFromScaled (4592177227488431/6250000000000000:ℚ) (6353257596324,6357595702786)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (1556655563/3212184000:ℚ) (2137397030743,2152936797098), powerIntervalFromScaled (882523/1606092:ℚ) (2793222021533,2809997290787)⟩,⟨powerIntervalFromScaled (750910945220491117/1000000000000000000:ℚ) (6559998407773,6564161370074), powerIntervalFromScaled (855092778434634071/1000000000000000000:ℚ) (7942258381425,7945012254194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28768595039/51394944000:ℚ) (2905603063502,2922511993972), powerIntervalFromScaled (1595946611/2569747200:ℚ) (3625455252048,3642765959280)⟩,⟨powerIntervalFromScaled (667634078371191117/1000000000000000000:ℚ) (5517897595609,5522836720474), powerIntervalFromScaled (778272175158734071/1000000000000000000:ℚ) (6914781152137,6918620888804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (384895037/642436800:ℚ) (3358151994784,3375399875445), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4180299130419,4197451908364)⟩,⟨powerIntervalFromScaled (612165483462791117/1000000000000000000:ℚ) (4856632836074,4861913863996), powerIntervalFromScaled (733017282030534071/1000000000000000000:ℚ) (6331240967975,6335597135959)⟩⟩])

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB2T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB2T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/1606092:ℚ) (2793222021533,2809997290787), powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272)⟩,⟨powerIntervalFromScaled (107498018685377167/250000000000000000:ℚ) (2887782215565,2893184673891), powerIntervalFromScaled (424183898923462769/500000000000000000:ℚ) (7850502668279,7853362043999)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1595946611/2569747200:ℚ) (3625455252048,3642765959280), powerIntervalFromScaled (927505853/1070728000:ℚ) (7364917274610,7375500521679)⟩,⟨powerIntervalFromScaled (82615202250202167/250000000000000000:ℚ) (1960152022369,1964964395609), powerIntervalFromScaled (382572237397712769/500000000000000000:ℚ) (6743811919091,6747810923217)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4180299130419,4197451908364), powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585)⟩,⟨powerIntervalFromScaled (55819880502552167/250000000000000000:ℚ) (1100784094045,1104445141465), powerIntervalFromScaled (354830043479162769/500000000000000000:ℚ) (6036582292713,6041168943626)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB2T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB2T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB2T3Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272), powerIntervalFromScaled (429021187/401523000:ℚ) (11507707715340,11515333117448)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (137675340493522833/250000000000000000:ℚ) (4156299046907,4161793623874)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7364917274610,7375500521679), powerIntervalFromScaled (14280407417/12848736000:ℚ) (12510250537820,12523473731061)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (112719352842572833/250000000000000000:ℚ) (3096552979354,3102020174036)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14279786340414,14303803284833)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85827469283447833/250000000000000000:ℚ) (2073339403232,2078254095716)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (429021187/401523000:ℚ) (11507707715340,11515333117448), powerIntervalFromScaled (1066432811/803046000:ℚ) (18246069290373,18297900031220)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (643242484630934071/1000000000000000000:ℚ) (5223786734146,5228893555457)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14280407417/12848736000:ℚ) (12510250537820,12523473731061), powerIntervalFromScaled (8715372299/6424368000:ℚ) (19089991335832,19148302803516)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (728282761860534071/1000000000000000000:ℚ) (6271150374020,6275555250796)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14279786340414,14303803284833), powerIntervalFromScaled (2316775433/1606092000:ℚ) (21743059950897,21822866631440)⟩,⟨powerIntervalFromScaled (10216757776976071/250000000000000000:ℚ) (90439966800,91082631867), powerIntervalFromScaled (995739144652934071/1000000000000000000:ℚ) (9937356134974,9937450103222)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB2T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18246069290373,18297900031220), powerIntervalFromScaled (2341256059/1606092000:ℚ) (22233017525794,22316968235672)⟩,⟨powerIntervalFromScaled (280569999644750969/1000000000000000000:ℚ) (1540576688542,1544918805284), powerIntervalFromScaled (211594294135017783/250000000000000000:ℚ) (7823408229020,7826298451165)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8715372299/6424368000:ℚ) (19089991335832,19148302803516), powerIntervalFromScaled (38011826377/25697472000:ℚ) (22932957754409,23022917347383)⟩,⟨powerIntervalFromScaled (364962204190650969/1000000000000000000:ℚ) (2268616293572,2273685900876), powerIntervalFromScaled (229243021927792783/250000000000000000:ℚ) (8802368931878,8804058734190)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (21743059950897,21822866631440), powerIntervalFromScaled (252516587/160609200:ℚ) (26098847088386,26217212717914)⟩,⟨powerIntervalFromScaled (630269065697150969/1000000000000000000:ℚ) (5069472606932,5074657539071), powerIntervalFromScaled (309100406191067783/250000000000000000:ℚ) (13659253638022,13665674150138)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199), powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640)⟩ ![
    ⟨⟨powerIntervalFromScaled (2341256059/1606092000:ℚ) (22233017525794,22316968235672), powerIntervalFromScaled (978180511/642436800:ℚ) (24383038404468,24485766780452)⟩,⟨powerIntervalFromScaled (14650926282215721/25000000000000000:ℚ) (4554657976424,4560051110408), powerIntervalFromScaled (906492002904642599/1000000000000000000:ℚ) (8654712497277,8656594311592)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38011826377/25697472000:ℚ) (22932957754409,23022917347383), powerIntervalFromScaled (15834797987/10278988800:ℚ) (24994458072128,25102694814708)⟩,⟨powerIntervalFromScaled (16400776853753221/25000000000000000:ℚ) (5377346241816,5382368527302), powerIntervalFromScaled (968184806330242599/1000000000000000000:ℚ) (9535309677311,9535992442564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (252516587/160609200:ℚ) (26098847088386,26217212717914), powerIntervalFromScaled (5258722177/3212184000:ℚ) (28434736165928,28575247528936)⟩,⟨powerIntervalFromScaled (24315500188695721/25000000000000000:ℚ) (9599663920314,9600254123697), powerIntervalFromScaled (1315440077753042599/1000000000000000000:ℚ) (14961425694040,14970512501159)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (978180511/642436800:ℚ) (24383038404468,24485766780452), powerIntervalFromScaled (79676453/50190375:ℚ) (26638161606448,26761555001313)⟩,⟨powerIntervalFromScaled (174453159905526279/250000000000000000:ℚ) (5888853270549,5893547399981), powerIntervalFromScaled (520398284619221949/500000000000000000:ℚ) (10605199292052,10606138440801)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15834797987/10278988800:ℚ) (24994458072128,25102694814708), powerIntervalFromScaled (6860360593/4282912000:ℚ) (27149917862465,27278130200272)⟩,⟨powerIntervalFromScaled (189738651597026279/250000000000000000:ℚ) (6663675200964,6667746623893), powerIntervalFromScaled (546227044567171949/500000000000000000:ℚ) (11387617297742,11389847493395)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5258722177/3212184000:ℚ) (28434736165928,28575247528936), powerIntervalFromScaled (2733556307/1606092000:ℚ) (30876646317523,31041285567656)⟩,⟨powerIntervalFromScaled (275745603942026279/250000000000000000:ℚ) (11549251578518,11551758787040), powerIntervalFromScaled (734384812936371949/500000000000000000:ℚ) (17592829486046,17607813107675)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB2T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (25/32:ℚ) (5910752364773,5925361677531)⟩ ![
    ⟨⟨powerIntervalFromScaled (79676453/50190375:ℚ) (26638161606448,26761555001313), powerIntervalFromScaled (10406976421/6424368000:ℚ) (27805302231230,27939752948113)⟩,⟨powerIntervalFromScaled (867929049631306661/1000000000000000000:ℚ) (8118342119721,8120889080130), powerIntervalFromScaled (527622239905094931/500000000000000000:ℚ) (10822235505130,10823524310681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6860360593/4282912000:ℚ) (27149917862465,27278130200272), powerIntervalFromScaled (167798991413/102789888000:ℚ) (28263020978363,28401872298545)⟩,⟨powerIntervalFromScaled (919104675233006661/1000000000000000000:ℚ) (8832513363539,8834163506546), powerIntervalFromScaled (550728207426694931/500000000000000000:ℚ) (11525778844503,11528245611778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2733556307/1606092000:ℚ) (30876646317523,31041285567656), powerIntervalFromScaled (2228523133/1284873600:ℚ) (32137514853566,32314977493462)⟩,⟨powerIntervalFromScaled (1291777520738806661/1000000000000000000:ℚ) (14567617562072,14575879248599), powerIntervalFromScaled (746383467172544931/500000000000000000:ℚ) (18016830580722,18032822499920)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5910752364773,5925361677531), powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212)⟩ ![
    ⟨⟨powerIntervalFromScaled (10406976421/6424368000:ℚ) (27805302231230,27939752948113), powerIntervalFromScaled (5307683429/3212184000:ℚ) (28998914834469,29144914961863)⟩,⟨powerIntervalFromScaled (231677182530131493/250000000000000000:ℚ) (8940266189774,8941773308183), powerIntervalFromScaled (1120251862763213563/1000000000000000000:ℚ) (11815948071247,11818919794654)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167798991413/102789888000:ℚ) (28263020978363,28401872298545), powerIntervalFromScaled (85474664297/51394944000:ℚ) (29399778198310,29549710064226)⟩,⟨powerIntervalFromScaled (243120151208456493/250000000000000000:ℚ) (9597639092440,9598232218071), powerIntervalFromScaled (1160731372999513563/1000000000000000000:ℚ) (12448648468320,12452758179222)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2228523133/1284873600:ℚ) (32137514853566,32314977493462), powerIntervalFromScaled (5675503051/3212184000:ℚ) (33425073237951,33615873981505)⟩,⟨powerIntervalFromScaled (339982498088531493/250000000000000000:ℚ) (15710875213531,15721575208155), powerIntervalFromScaled (1567347764727413563/1000000000000000000:ℚ) (19354961091205,19374232408543)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212), powerIntervalFromScaled (27/32:ℚ) (6963624808685,6975465996348)⟩ ![
    ⟨⟨powerIntervalFromScaled (5307683429/3212184000:ℚ) (28998914834469,29144914961863), powerIntervalFromScaled (2164751459/1284873600:ℚ) (30219062475636,30377110633747)⟩,⟨powerIntervalFromScaled (246396289626183097/250000000000000000:ℚ) (9788580118725,9788894871959), powerIntervalFromScaled (1185395740949459363/1000000000000000000:ℚ) (12839289679347,12844126412035)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85474664297/51394944000:ℚ) (29399778198310,29549710064226), powerIntervalFromScaled (2321328877/1370531840:ℚ) (30560242381068,30721701835339)⟩,⟨powerIntervalFromScaled (256417873722208097/250000000000000000:ℚ) (10379501482658,10380084133814), powerIntervalFromScaled (1219854861108659363/1000000000000000000:ℚ) (13391475301560,13397370196690)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5675503051/3212184000:ℚ) (33425073237951,33615873981505), powerIntervalFromScaled (11559396539/6424368000:ℚ) (34739380885254,34944040644912)⟩,⟨powerIntervalFromScaled (357050249713233097/250000000000000000:ℚ) (16883418299767,16896749616220), powerIntervalFromScaled (1642088742065959363/1000000000000000000:ℚ) (20726300909580,20749078062601)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6963624808685,6975465996348), powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633)⟩ ![
    ⟨⟨powerIntervalFromScaled (2164751459/1284873600:ℚ) (30219062475636,30377110633747), powerIntervalFromScaled (2758036933/1606092000:ℚ) (31465807133961,31636408376245)⟩,⟨powerIntervalFromScaled (1044553061531844223/1000000000000000000:ℚ) (10661494027238,10662523231283), powerIntervalFromScaled (250133966314780247/200000000000000000:ℚ) (13891513432557,13898396268366)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2321328877/1370531840:ℚ) (30560242381068,30721701835339), powerIntervalFromScaled (44312500739/25697472000:ℚ) (31744465534941,31917905021873)⟩,⟨powerIntervalFromScaled (1078671052075044223/1000000000000000000:ℚ) (11177119138368,11178993776759), powerIntervalFromScaled (255763899227340247/200000000000000000:ℚ) (14353388362721,14361207913292)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11559396539/6424368000:ℚ) (34739380885254,34944040644912), powerIntervalFromScaled (367743343/200761500:ℚ) (36080496257699,36299542056961)⟩,⟨powerIntervalFromScaled (1496584902493644223/1000000000000000000:ℚ) (18084585989780,18100740441151), powerIntervalFromScaled (343396639929100247/200000000000000000:ℚ) (22130174910937,22156683116621)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB2T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633), powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615)⟩ ![
    ⟨⟨powerIntervalFromScaled (2758036933/1606092000:ℚ) (31465807133961,31636408376245), powerIntervalFromScaled (11240538169/6424368000:ℚ) (32739209747210,32922875465231)⟩,⟨powerIntervalFromScaled (220721485903199813/200000000000000000:ℚ) (11558869856326,11561393657018), powerIntervalFromScaled (658034085206042781/500000000000000000:ℚ) (14971924478814,14981033499438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44312500739/25697472000:ℚ) (31744465534941,31917905021873), powerIntervalFromScaled (180400340137/102789888000:ℚ) (32952498846483,33138376136947)⟩,⟨powerIntervalFromScaled (226294653922799813/200000000000000000:ℚ) (11990282488663,11993562781459), powerIntervalFromScaled (668809118791842781/500000000000000000:ℚ) (15333562396123,15343443311421)⟩⟩,
    ⟨⟨powerIntervalFromScaled (367743343/200761500:ℚ) (36080496257699,36299542056961), powerIntervalFromScaled (11976177413/6424368000:ℚ) (37448476897194,37682441785877)⟩,⟨powerIntervalFromScaled (313015268377959813/200000000000000000:ℚ) (19313756856749,19332925056684), powerIntervalFromScaled (896012401238342781/500000000000000000:ℚ) (23565945495639,23596408749905)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615), powerIntervalFromScaled (59/64:ℚ) (8409137236893,8415980486319)⟩ ![
    ⟨⟨powerIntervalFromScaled (11240538169/6424368000:ℚ) (32739209747210,32922875465231), powerIntervalFromScaled (907578671/513949440:ℚ) (33385926554278,33576318237424)⟩,⟨powerIntervalFromScaled (1197169271259292689/1000000000000000000:ℚ) (13027116965165,13032309685864), powerIntervalFromScaled (1315559102063882257/1000000000000000000:ℚ) (14963415045626,14972506060994)⟩⟩,
    ⟨⟨powerIntervalFromScaled (180400340137/102789888000:ℚ) (32952498846483,33138376136947), powerIntervalFromScaled (72790203491/41115955200:ℚ) (33565460089216,33757729590110)⟩,⟨powerIntervalFromScaled (1218498181186592689/1000000000000000000:ℚ) (13369595217997,13375447520273), powerIntervalFromScaled (1333700237332482257/1000000000000000000:ℚ) (15267608385867,15277347556826)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11976177413/6424368000:ℚ) (37448476897194,37682441785877), powerIntervalFromScaled (24160745263/12848736000:ℚ) (38142559429798,38384185617573)⟩,⟨powerIntervalFromScaled (1668095986257692689/1000000000000000000:ℚ) (21210463689979,21234511838221), powerIntervalFromScaled (1796345840078782257/1000000000000000000:ℚ) (23649494115282,23680191667262)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8409137236893,8415980486319), powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734)⟩ ![
    ⟨⟨powerIntervalFromScaled (907578671/513949440:ℚ) (33385926554278,33576318237424), powerIntervalFromScaled (5724464303/3212184000:ℚ) (34039330248379,34236578079806)⟩,⟨powerIntervalFromScaled (613707588167063277/500000000000000000:ℚ) (13513614647855,13519748294727), powerIntervalFromScaled (1347677810913413283/1000000000000000000:ℚ) (15503316460542,15513564167011)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72790203491/41115955200:ℚ) (33565460089216,33757729590110), powerIntervalFromScaled (30591779553/17131648000:ℚ) (34184392707750,34383170826397)⟩,⟨powerIntervalFromScaled (622684264913963277/500000000000000000:ℚ) (13805072095090,13811782175119), powerIntervalFromScaled (1362337085572513283/1000000000000000000:ℚ) (15751756243059,15762545810837)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24160745263/12848736000:ℚ) (38142559429798,38384185617573), powerIntervalFromScaled (243691357/128487360:ℚ) (38843379455740,39092802427860)⟩,⟨powerIntervalFromScaled (851539231943063277/500000000000000000:ℚ) (21867318424955,21893117536160), powerIntervalFromScaled (1833300245718813283/1000000000000000000:ℚ) (24367863028831,24400593366882)⟩⟩]))

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB2T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734), powerIntervalFromScaled (61/64:ℚ) (9027951223397,9032286512877)⟩ ![
    ⟨⟨powerIntervalFromScaled (5724464303/3212184000:ℚ) (34039330248379,34236578079806), powerIntervalFromScaled (23106247649/12848736000:ℚ) (34699428169841,34903663099583)⟩,⟨powerIntervalFromScaled (1257681107067273587/1000000000000000000:ℚ) (14006101456991,14013214551813), powerIntervalFromScaled (1379823354361443939/1000000000000000000:ℚ) (16049751885841,16061199197887)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30591779553/17131648000:ℚ) (34184392707750,34383170826397), powerIntervalFromScaled (370251691817/205579776000:ℚ) (34809302881201,35014706670635)⟩,⟨powerIntervalFromScaled (1272187353004373587/1000000000000000000:ℚ) (14244135131348,14251731054796), powerIntervalFromScaled (1390927711466643939/1000000000000000000:ℚ) (16239912900325,16251784318842)⟩⟩,
    ⟨⟨powerIntervalFromScaled (243691357/128487360:ℚ) (38843379455740,39092802427860), powerIntervalFromScaled (24577526137/12848736000:ℚ) (39550943922214,39808299894537)⟩,⟨powerIntervalFromScaled (1738086027803373587/1000000000000000000:ℚ) (22531016417222,22558615016887), powerIntervalFromScaled (1870287033856843939/1000000000000000000:ℚ) (25093701325553,25128518094535)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9027951223397,9032286512877), powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992)⟩ ![
    ⟨⟨powerIntervalFromScaled (23106247649/12848736000:ℚ) (34699428169841,34903663099583), powerIntervalFromScaled (11657319043/6424368000:ℚ) (35366227600438,35577581340022)⟩,⟨powerIntervalFromScaled (40248953422789661/31250000000000000:ℚ) (14504506608414,14512637546193), powerIntervalFromScaled (1411995102490943707/1000000000000000000:ℚ) (16602649944423,16615339650979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (370251691817/205579776000:ℚ) (34809302881201,35014706670635), powerIntervalFromScaled (186701014499/102789888000:ℚ) (35440196742191,35652343896888)⟩,⟨powerIntervalFromScaled (40592311895789661/31250000000000000:ℚ) (14686698226616,14695207739026), powerIntervalFromScaled (1419471358177543707/1000000000000000000:ℚ) (16731989705027,16744974094241)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24577526137/12848736000:ℚ) (39550943922214,39808299894537), powerIntervalFromScaled (12392958287/6424368000:ℚ) (40265259724325,40530685638490)⟩,⟨powerIntervalFromScaled (27704970074477643/15625000000000000:ℚ) (23201491444132,23230937906045), powerIntervalFromScaled (1907305532337743707/1000000000000000000:ℚ) (25826941373875,25863898070132)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992), powerIntervalFromScaled (63/64:ℚ) (9670123614204,9671646619714)⟩ ![
    ⟨⟨powerIntervalFromScaled (11657319043/6424368000:ℚ) (35366227600438,35577581340022), powerIntervalFromScaled (23523028523/12848736000:ℚ) (36039735764379,36258340781521)⟩,⟨powerIntervalFromScaled (659135421192635967/500000000000000000:ℚ) (15008761486482,15017948535357), powerIntervalFromScaled (722096219873725983/500000000000000000:ℚ) (17161941341553,17175916105833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (186701014499/102789888000:ℚ) (35440196742191,35652343896888), powerIntervalFromScaled (7383379729/4030976000:ℚ) (36077080377597,36296089229256)⟩,⟨powerIntervalFromScaled (662833878280285967/500000000000000000:ℚ) (15132677266156,15142127794040), powerIntervalFromScaled (723983642260475983/500000000000000000:ℚ) (17227899943735,17242028090585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12392958287/6424368000:ℚ) (40265259724325,40530685638490), powerIntervalFromScaled (24994307011/12848736000:ℚ) (40986333705924,41259967224594)⟩,⟨powerIntervalFromScaled (904087027386985967/500000000000000000:ℚ) (23878678919645,23910021466322), powerIntervalFromScaled (972177542027375983/500000000000000000:ℚ) (26567517155862,26606667127466)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9670123614204,9671646619714), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (23523028523/12848736000:ℚ) (36039735764379,36258340781521), powerIntervalFromScaled (296642737/160609200:ℚ) (36719959829268,36945949342661)⟩,⟨powerIntervalFromScaled (674296788218837231/500000000000000000:ℚ) (15518799521319,15529080822526), powerIntervalFromScaled (369103691103982281/250000000000000000:ℚ) (17727558751434,17742861110822)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7383379729/4030976000:ℚ) (36077080377597,36296089229256), powerIntervalFromScaled (296642737/160609200:ℚ) (36719959829268,36945949342661)⟩,⟨powerIntervalFromScaled (676164018879737231/500000000000000000:ℚ) (15581990024428,15592408676390), powerIntervalFromScaled (369103691103982281/250000000000000000:ℚ) (17727558751434,17742861110822)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24994307011/12848736000:ℚ) (40986333705924,41259967224594), powerIntervalFromScaled (3150337181/1606092000:ℚ) (41714172660409,41996152162590)⟩,⟨powerIntervalFromScaled (921626685296087231/500000000000000000:ℚ) (24562515818143,24595802521284), powerIntervalFromScaled (495358761602207281/250000000000000000:ℚ) (27315364194039,27356760641067)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB2T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB2T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB2T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB2T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB2T3Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB2T3Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (433023365904,439453256137), powerIntervalFromScaled (461763727/1070728000:ℚ) (1667237979629,1681319261646)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (236673424204244931/500000000000000000:ℚ) (3326306528107,3331820514008)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (98927592611,101094864832), powerIntervalFromScaled (4253796047/12848736000:ℚ) (949339668525,959892207055)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (253378212868894931/500000000000000000:ℚ) (3677508068672,3683047921189)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (98927592611,101094864832), powerIntervalFromScaled (739617643/2141456000:ℚ) (1038902921794,1050006497715)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (253378212868894931/500000000000000000:ℚ) (3677508068672,3683047921189)⟩⟩]

private theorem secondLLLChecked : secondLLL.check smallRowParametersB2T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) false)=true :=
  by decide +kernel

private def secondLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199)⟩ ![
    ⟨⟨powerIntervalFromScaled (461763727/1070728000:ℚ) (1667237979629,1681319261646), powerIntervalFromScaled (3420234299/6424368000:ℚ) (2611320652931,2627834131292)⟩,⟨powerIntervalFromScaled (63026346511526279/250000000000000000:ℚ) (1316162586242,1320184910742), powerIntervalFromScaled (546571526896542599/1000000000000000000:ℚ) (4110508877618,4116011533726)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4253796047/12848736000:ℚ) (949339668525,959892207055), powerIntervalFromScaled (11290109653/25697472000:ℚ) (1734524846863,1748849542949)⟩,⟨powerIntervalFromScaled (85000961220101279/250000000000000000:ℚ) (2044022320731,2048911425265), powerIntervalFromScaled (618361358006942599/1000000000000000000:ℚ) (4929146760248,4934396594125)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/2141456000:ℚ) (1038902921794,1050006497715), powerIntervalFromScaled (5920919543/12848736000:ℚ) (1920066390352,1934999949742)⟩,⟨powerIntervalFromScaled (80347201050276279/250000000000000000:ℚ) (1881473369648,1886208850682), powerIntervalFromScaled (609405032680042599/1000000000000000000:ℚ) (4824436779592,4829731137001)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199), powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576)⟩ ![
    ⟨⟨powerIntervalFromScaled (3420234299/6424368000:ℚ) (2611320652931,2627834131292), powerIntervalFromScaled (499341369/856582400:ℚ) (3168024223764,3185167015572)⟩,⟨powerIntervalFromScaled (392826369050250969/1000000000000000000:ℚ) (2528051034223,2533287603278), powerIntervalFromScaled (535464391625697619/1000000000000000000:ℚ) (3988166942048,3993687395745)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11290109653/25697472000:ℚ) (1734524846863,1748849542949), powerIntervalFromScaled (5072547373/10278988800:ℚ) (2221658389637,2237404585572)⟩,⟨powerIntervalFromScaled (487602612050250969/1000000000000000000:ℚ) (3474780336767,3480311744891), powerIntervalFromScaled (623143972232497619/1000000000000000000:ℚ) (4985355507701,4990580056541)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5920919543/12848736000:ℚ) (1920066390352,1934999949742), powerIntervalFromScaled (4441684257/8565824000:ℚ) (2468756644851,2485023479909)⟩,⟨powerIntervalFromScaled (462840722616550969/1000000000000000000:ℚ) (3218223949575,3223719003589), powerIntervalFromScaled (604589817883597619/1000000000000000000:ℚ) (4768439908625,4773756678158)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576), powerIntervalFromScaled (17/32:ℚ) (2599481606076,2615976024113)⟩ ![
    ⟨⟨powerIntervalFromScaled (499341369/856582400:ℚ) (3168024223764,3185167015572), powerIntervalFromScaled (919405471/1511616000:ℚ) (3467845461285,3485130779169)⟩,⟨powerIntervalFromScaled (6971451478404579/15625000000000000:ℚ) (3049119853214,3054574252813), powerIntervalFromScaled (129436659097003889/250000000000000000:ℚ) (3795482115815,3801019079290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5072547373/10278988800:ℚ) (2221658389637,2237404585572), powerIntervalFromScaled (53507991289/102789888000:ℚ) (2489300823678,2505605537953)⟩,⟨powerIntervalFromScaled (8501959667804579/15625000000000000:ℚ) (4083464065504,4088971133408), powerIntervalFromScaled (153095804950178889/250000000000000000:ℚ) (4859175286589,4864455248206)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4441684257/8565824000:ℚ) (2468756644851,2485023479909), powerIntervalFromScaled (1654901131/3023232000:ℚ) (2770640823227,2787386697917)⟩,⟨powerIntervalFromScaled (8061676605360829/15625000000000000:ℚ) (3776085598288,3781623420423), powerIntervalFromScaled (146918348569828889/250000000000000000:ℚ) (4573386758473,4578773795614)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2599481606076,2615976024113), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (919405471/1511616000:ℚ) (3467845461285,3485130779169), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3782086529919,3799390585036)⟩,⟨powerIntervalFromScaled (452749941233201103/1000000000000000000:ℚ) (3115497882761,3120969881259), powerIntervalFromScaled (130818951711092783/250000000000000000:ℚ) (3855284543529,3860817924102)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53507991289/102789888000:ℚ) (2489300823678,2505605537953), powerIntervalFromScaled (3518156803/6424368000:ℚ) (2773145043558,2789894220585)⟩,⟨powerIntervalFromScaled (553699577678301103/1000000000000000000:ℚ) (4189643915373,4195132130963), powerIntervalFromScaled (155282567651267783/250000000000000000:ℚ) (4961664132189,4966899455233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1654901131/3023232000:ℚ) (2770640823227,2787386697917), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3091059993153,3108145177938)⟩,⟨powerIntervalFromScaled (521874481943001103/1000000000000000000:ℚ) (3840099751895,3845634175299), powerIntervalFromScaled (148249067662542783/250000000000000000:ℚ) (4634479877414,4639846227178)⟩⟩])))

private theorem secondLLRChecked : secondLLR.check smallRowParametersB2T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) true)=true :=
  by decide +kernel

private def secondLL : SmallRowFastTree := .split secondLLL secondLLR

private theorem secondLLChecked : secondLL.check smallRowParametersB2T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  SmallRowFastTree.check_split secondLLLChecked secondLLRChecked

private def secondLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (15/32:ℚ) (1991154354864,2006298346192)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3782086529919,3799390585036), powerIntervalFromScaled (5643065627/8565824000:ℚ) (4110823991097,4128016484484)⟩,⟨powerIntervalFromScaled (113866687154526071/250000000000000000:ℚ) (3143050331030,3148529006762), powerIntervalFromScaled (32808803847777599/62500000000000000:ℚ) (3873352067698,3878884090256)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3518156803/6424368000:ℚ) (2773145043558,2789894220585), powerIntervalFromScaled (59073026407/102789888000:ℚ) (3073298217293,3090368836886)⟩,⟨powerIntervalFromScaled (139807878344476071/250000000000000000:ℚ) (4251391379658,4256866763477), powerIntervalFromScaled (39114688137533849/62500000000000000:ℚ) (5017072212966,5022282072941)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3091059993153,3108145177938), powerIntervalFromScaled (10366582199/17131648000:ℚ) (3430138414904,3447412728283)⟩,⟨powerIntervalFromScaled (130881781059551071/250000000000000000:ℚ) (3858009855654,3863543039529), powerIntervalFromScaled (37127719702565099/62500000000000000:ℚ) (4646530145082,4651892270831)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1991154354864,2006298346192), powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610)⟩ ![
    ⟨⟨powerIntervalFromScaled (5643065627/8565824000:ℚ) (4110823991097,4128016484484), powerIntervalFromScaled (8789424409/12848736000:ℚ) (4454131791528,4471076109405)⟩,⟨powerIntervalFromScaled (28395883178610897/62500000000000000:ℚ) (3131554460515,3137030394646), powerIntervalFromScaled (522754393307018553/1000000000000000000:ℚ) (3849632249788,3855166029072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59073026407/102789888000:ℚ) (3073298217293,3090368836886), powerIntervalFromScaled (30927771983/51394944000:ℚ) (3389862995845,3407123404497)⟩,⟨powerIntervalFromScaled (35045587584285897/62500000000000000:ℚ) (4268160552930,4273632218149), powerIntervalFromScaled (626506970687418553/1000000000000000000:ℚ) (5025002025292,5030208165557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10366582199/17131648000:ℚ) (3430138414904,3447412728283), powerIntervalFromScaled (16291480141/25697472000:ℚ) (3787995043782,3805298243856)⟩,⟨powerIntervalFromScaled (32556994838292147/62500000000000000:ℚ) (3829680512727,3835215599440), powerIntervalFromScaled (590822950926318553/1000000000000000000:ℚ) (4609504296886,4614879251198)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610), powerIntervalFromScaled (13/32:ℚ) (1468012949623,1481296350485)⟩ ![
    ⟨⟨powerIntervalFromScaled (8789424409/12848736000:ℚ) (4454131791528,4471076109405), powerIntervalFromScaled (3645700151/5139494400:ℚ) (4812081447955,4828634844115)⟩,⟨powerIntervalFromScaled (44936412284409091/100000000000000000:ℚ) (3081269705732,3086732897983), powerIntervalFromScaled (516730468531163913/1000000000000000000:ℚ) (3784524080370,3790061547322)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30927771983/51394944000:ℚ) (3389862995845,3407123404497), powerIntervalFromScaled (2585522461/4111595520:ℚ) (3722937903653,3740248119025)⟩,⟨powerIntervalFromScaled (55820279535309091/100000000000000000:ℚ) (4239886925620,4245364803049), powerIntervalFromScaled (623157348099463913/1000000000000000000:ℚ) (4985512996840,4990737473490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16291480141/25697472000:ℚ) (3787995043782,3805298243856), powerIntervalFromScaled (34066173967/51394944000:ℚ) (4164743994424,4181906138389)⟩,⟨powerIntervalFromScaled (51403699341669091/100000000000000000:ℚ) (3755527674232,3761066242772), powerIntervalFromScaled (583344143305763913/1000000000000000000:ℚ) (4523889950208,4529292848501)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1468012949623,1481296350485), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (3645700151/5139494400:ℚ) (4812081447955,4828634844115), powerIntervalFromScaled (1573179391/2141456000:ℚ) (5184742212603,5200755979171)⟩,⟨powerIntervalFromScaled (88114018787011407/200000000000000000:ℚ) (2992936945991,2998374751945), powerIntervalFromScaled (101376955334839081/200000000000000000:ℚ) (3678878944395,3684418795695)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2585522461/4111595520:ℚ) (3722937903653,3740248119025), powerIntervalFromScaled (16855144771/25697472000:ℚ) (4072617679620,4089829671486)⟩,⟨powerIntervalFromScaled (110332544940711407/200000000000000000:ℚ) (4166981607594,4172474190254), powerIntervalFromScaled (123159826220879081/200000000000000000:ℚ) (4899117765723,4904380713486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34066173967/51394944000:ℚ) (4164743994424,4181906138389), powerIntervalFromScaled (2962448971/4282912000:ℚ) (4560494945486,4577336720990)⟩,⟨powerIntervalFromScaled (100582403950631407/200000000000000000:ℚ) (3636523198881,3642062731331), powerIntervalFromScaled (114323704405459081/200000000000000000:ℚ) (4390700251095,4396141758878)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB2T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (11/32:ℚ) (1028482640073,1039524042953)⟩ ![
    ⟨⟨powerIntervalFromScaled (1573179391/2141456000:ℚ) (5184742212603,5200755979171), powerIntervalFromScaled (19527804629/25697472000:ℚ) (5572181221933,5587500849617)⟩,⟨powerIntervalFromScaled (427966890716383611/1000000000000000000:ℚ) (2867788011232,2873183102663), powerIntervalFromScaled (493234819901307863/1000000000000000000:ℚ) (3534009809516,3539545480324)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16855144771/25697472000:ℚ) (4072617679620,4089829671486), powerIntervalFromScaled (70203096643/102789888000:ℚ) (4438993576662,4455951527046)⟩,⟨powerIntervalFromScaled (541121822973483611/1000000000000000000:ℚ) (4050333899364,4055846004312), powerIntervalFromScaled (604447273199607863/1000000000000000000:ℚ) (4766785430259,4772102846991)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2962448971/4282912000:ℚ) (4560494945486,4577336720990), powerIntervalFromScaled (37032601337/51394944000:ℚ) (4975353494613,4991686526285)⟩,⟨powerIntervalFromScaled (487548323049583611/1000000000000000000:ℚ) (3474210985217,3479742345034), powerIntervalFromScaled (555659546613007863/1000000000000000000:ℚ) (4211487959059,4216971790694)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1028482640073,1039524042953), powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507)⟩ ![
    ⟨⟨powerIntervalFromScaled (19527804629/25697472000:ℚ) (5572181221933,5587500849617), powerIntervalFromScaled (10088728283/12848736000:ℚ) (5974463630911,5988928959730)⟩,⟨powerIntervalFromScaled (411571017227233143/1000000000000000000:ℚ) (2707566402355,2712894754366), powerIntervalFromScaled (743437743857889/1562500000000000:ℚ) (3351709445299,3357227107222)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70203096643/102789888000:ℚ) (4438993576662,4455951527046), powerIntervalFromScaled (36492807101/51394944000:ℚ) (4822153626335,4838694171166)⟩,⟨powerIntervalFromScaled (526594496083633143/1000000000000000000:ℚ) (3891322446019,3896852992076), powerIntervalFromScaled (3681993253725931/6250000000000000:ℚ) (4589952023975,4595333572403)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37032601337/51394944000:ℚ) (4975353494613,4991686526285), powerIntervalFromScaled (19257907511/25697472000:ℚ) (5409421471571,5425048605519)⟩,⟨powerIntervalFromScaled (467959052648333143/1000000000000000000:ℚ) (3270736214915,3276241138250), powerIntervalFromScaled (836692076251639/1562500000000000:ℚ) (3988370134968,3993890563740)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (10088728283/12848736000:ℚ) (5974463630911,5988928959730), powerIntervalFromScaled (536919011/642436800:ℚ) (6823810078777,6836064429544)⟩,⟨powerIntervalFromScaled (348304231344791117/1000000000000000000:ℚ) (2117881015093,2122833391521), powerIntervalFromScaled (471386118417834071/1000000000000000000:ℚ) (3306048624455,3311559469713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36492807101/51394944000:ℚ) (4822153626335,4838694171166), powerIntervalFromScaled (1963766233/2569747200:ℚ) (5639163587643,5654350155670)⟩,⟨powerIntervalFromScaled (466475658732191117/1000000000000000000:ℚ) (3255489091997,3260991281376), powerIntervalFromScaled (586617118875434071/1000000000000000000:ℚ) (4561294327946,4566685314805)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19257907511/25697472000:ℚ) (5409421471571,5425048605519), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6335575824675,6349165894069)⟩,⟨powerIntervalFromScaled (396994084892291117/1000000000000000000:ℚ) (2567622795381,2572881199790), powerIntervalFromScaled (527890334351834071/1000000000000000000:ℚ) (3905423199153,3910952499191)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB2T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB2T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (536919011/642436800:ℚ) (6823810078777,6836064429544), powerIntervalFromScaled (519/500:ℚ) (10822769010829,10826806200270)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (222654496061262769/500000000000000000:ℚ) (3040435122935,3045887060042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1963766233/2569747200:ℚ) (5639163587643,5654350155670), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9594351158697,9596216634537)⟩,⟨powerIntervalFromScaled (27097299428752167/250000000000000000:ℚ) (380006232431,381880767326), powerIntervalFromScaled (281886820617962769/500000000000000000:ℚ) (4302306583693,4307770370972)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6335575824675,6349165894069), powerIntervalFromScaled (519/500:ℚ) (10822769010829,10826806200270)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (247066208766362769/500000000000000000:ℚ) (3543478736207,3549014949329)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB2T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB2T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB2T3Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10822769010829,10826806200270), powerIntervalFromScaled (3983898929/3212184000:ℚ) (15784714908876,15818737575212)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1135459393803/2500000000000:ℚ) (3130029213196,3135504778809)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9594351158697,9596216634537), powerIntervalFromScaled (15383866283/12848736000:ℚ) (14648555195963,14674957181425)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (135922287257/400000000000:ℚ) (2042269635484,2047157190302)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10822769010829,10826806200270), powerIntervalFromScaled (8151707669/6424368000:ℚ) (16567102370496,16606600484307)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5329700484307/10000000000000:ℚ) (3960855798716,3966379460548)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (3983898929/3212184000:ℚ) (15784714908876,15818737575212), powerIntervalFromScaled (574496653/428291200:ℚ) (18638137253853,18692956232884)⟩,⟨powerIntervalFromScaled (309808466565683611/1000000000000000000:ℚ) (1782555019856,1787186768386), powerIntervalFromScaled (682748104797334071/1000000000000000000:ℚ) (5702712736885,5707534337873)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15383866283/12848736000:ℚ) (14648555195963,14674957181425), powerIntervalFromScaled (15788353/12092928:ℚ) (17599785094535,17646777845867)⟩,⟨powerIntervalFromScaled (196192495274383611/1000000000000000000:ℚ) (910001292357,913289355378), powerIntervalFromScaled (578130266095634071/1000000000000000000:ℚ) (4464508771393,4469929622530)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8151707669/6424368000:ℚ) (16567102370496,16606600484307), powerIntervalFromScaled (5928876341/4282912000:ℚ) (19925740558317,19990644854309)⟩,⟨powerIntervalFromScaled (388047212727683611/1000000000000000000:ℚ) (2482916959272,2488127484401), powerIntervalFromScaled (812516966939834071/1000000000000000000:ℚ) (7367167941304,7370556000290)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610)⟩ ![
    ⟨⟨powerIntervalFromScaled (574496653/428291200:ℚ) (18638137253853,18692956232884), powerIntervalFromScaled (17884551527/12848736000:ℚ) (20159019947610,20225794533091)⟩,⟨powerIntervalFromScaled (54066133264089091/100000000000000000:ℚ) (4045262266108,4050775106236), powerIntervalFromScaled (151058474955759081/200000000000000000:ℚ) (6616407159854,6620520620237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15788353/12092928:ℚ) (17599785094535,17646777845867), powerIntervalFromScaled (69883017809/51394944000:ℚ) (19183005814838,19242042563743)⟩,⟨powerIntervalFromScaled (43682611670909091/100000000000000000:ℚ) (2955580816984,2961006712922), powerIntervalFromScaled (131383435568799081/200000000000000000:ℚ) (5388038887229,5393055038519)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5928876341/4282912000:ℚ) (19925740558317,19990644854309), powerIntervalFromScaled (37056471731/25697472000:ℚ) (21728220976637,21807902963574)⟩,⟨powerIntervalFromScaled (66942166308729091/100000000000000000:ℚ) (5539654371590,5544580138819), powerIntervalFromScaled (182700643565419081/200000000000000000:ℚ) (8753406578798,8755160467213)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (17884551527/12848736000:ℚ) (20159019947610,20225794533091), powerIntervalFromScaled (2316775433/1606092000:ℚ) (21743059950897,21822866631440)⟩,⟨powerIntervalFromScaled (157197597956876071/250000000000000000:ℚ) (5051978674370,5057172019701), powerIntervalFromScaled (860743455560718553/1000000000000000000:ℚ) (8019620001894,8022283683671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69883017809/51394944000:ℚ) (19183005814838,19242042563743), powerIntervalFromScaled (9083191921/6424368000:ℚ) (20838436478807,20910730810141)⟩,⟨powerIntervalFromScaled (132797244637576071/250000000000000000:ℚ) (3941391296938,3946917072377), powerIntervalFromScaled (769529873430818553/1000000000000000000:ℚ) (6800772693955,6804719351704)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37056471731/25697472000:ℚ) (21728220976637,21807902963574), powerIntervalFromScaled (4817460677/3212184000:ℚ) (23613352990827,23709251141778)⟩,⟨powerIntervalFromScaled (196427623682551071/250000000000000000:ℚ) (7012261420250,7016007493631), powerIntervalFromScaled (1049381906594518553/1000000000000000000:ℚ) (10733998736628,10735144587981)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB2T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (17/32:ℚ) (2599481606076,2615976024113)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (21743059950897,21822866631440), powerIntervalFromScaled (443741869/302323200:ℚ) (22558848974589,22645584054345)⟩,⟨powerIntervalFromScaled (751614994826501103/1000000000000000000:ℚ) (6569052257910,6573207323905), powerIntervalFromScaled (219809689601842783/250000000000000000:ℚ) (8274506830400,8276865477789)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9083191921/6424368000:ℚ) (20838436478807,20910730810141), powerIntervalFromScaled (29622717659/20557977600:ℚ) (21693336987956,21772726030644)⟩,⟨powerIntervalFromScaled (661152647617501103/1000000000000000000:ℚ) (5439242378969,5444228714457), powerIntervalFromScaled (197988239009317783/250000000000000000:ℚ) (7094406589915,7098072151810)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/3212184000:ℚ) (23613352990827,23709251141778), powerIntervalFromScaled (4621328501/3023232000:ℚ) (24587035818693,24691594013931)⟩,⟨powerIntervalFromScaled (938644298819501103/1000000000000000000:ℚ) (9110240505152,9111518051548), powerIntervalFromScaled (270959938591492783/250000000000000000:ℚ) (11255909832094,11257916862861)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2599481606076,2615976024113), powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576)⟩ ![
    ⟨⟨powerIntervalFromScaled (443741869/302323200:ℚ) (22558848974589,22645584054345), powerIntervalFromScaled (6394618467/4282912000:ℚ) (23390528312823,23484471222066)⟩,⟨powerIntervalFromScaled (6212428671825727/7812500000000000:ℚ) (7137135223368,7140758340047), powerIntervalFromScaled (231904045242753889/250000000000000000:ℚ) (8953153115073,8954642997029)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29622717659/20557977600:ℚ) (21693336987956,21772726030644), powerIntervalFromScaled (75448052927/51394944000:ℚ) (22566416284795,22653216297757)⟩,⟨powerIntervalFromScaled (22144989729074783/31250000000000000:ℚ) (6023812341532,6028408499643), powerIntervalFromScaled (211122672135028889/250000000000000000:ℚ) (7797758878193,7800678171613)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4621328501/3023232000:ℚ) (24587035818693,24691594013931), powerIntervalFromScaled (13340966367/8565824000:ℚ) (25581526851590,25695119601846)⟩,⟨powerIntervalFromScaled (7796949643781977/7812500000000000:ℚ) (9970720406151,9970764400304), powerIntervalFromScaled (287170254737253889/250000000000000000:ℚ) (12259198999797,12262962755824)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB2T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576), powerIntervalFromScaled (19/32:ℚ) (3294395349507,3311613771680)⟩ ![
    ⟨⟨powerIntervalFromScaled (6394618467/4282912000:ℚ) (23390528312823,23484471222066), powerIntervalFromScaled (39017362739/25697472000:ℚ) (24238130563922,24339564073513)⟩,⟨powerIntervalFromScaled (2618485805824119/3125000000000000:ℚ) (7708571104305,7711590494388), powerIntervalFromScaled (975172864270097619/1000000000000000000:ℚ) (9636768425247,9637304965646)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75448052927/51394944000:ℚ) (22566416284795,22653216297757), powerIntervalFromScaled (153678623413/102789888000:ℚ) (23457715018194,23552246418011)⟩,⟨powerIntervalFromScaled (2360950797065369/3125000000000000:ℚ) (6619138936134,6623249980822), powerIntervalFromScaled (896441098719897619/1000000000000000000:ℚ) (8513857219440,8515918674059)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13340966367/8565824000:ℚ) (25581526851590,25695119601846), powerIntervalFromScaled (81529011887/51394944000:ℚ) (26596872846436,26719879475314)⟩,⟨powerIntervalFromScaled (6606345698377613/6250000000000000:ℚ) (10848933396728,10850265670484), powerIntervalFromScaled (1213204404450197619/1000000000000000000:ℚ) (13284328361674,13290015195997)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3294395349507,3311613771680), powerIntervalFromScaled (39/64:ℚ) (3481803587130,3499092489174)⟩ ![
    ⟨⟨powerIntervalFromScaled (39017362739/25697472000:ℚ) (24238130563922,24339564073513), powerIntervalFromScaled (5245625161/3426329600:ℚ) (24667912836504,24773198717369)⟩,⟨powerIntervalFromScaled (450766947740268597/500000000000000000:ℚ) (8585136058595,8587107041582), powerIntervalFromScaled (978124202568345117/1000000000000000000:ℚ) (9679721797120,9680195947484)⟩⟩,
    ⟨⟨powerIntervalFromScaled (153678623413/102789888000:ℚ) (23457715018194,23552246418011), powerIntervalFromScaled (62027952877/41115955200:ℚ) (23910209196824,24008727729422)⟩,⟨powerIntervalFromScaled (411746170453868597/500000000000000000:ℚ) (7514089088847,7517321345189), powerIntervalFromScaled (901677103773645117/1000000000000000000:ℚ) (8587143155282,8589111577824)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81529011887/51394944000:ℚ) (26596872846436,26719879475314), powerIntervalFromScaled (54847079153/34263296000:ℚ) (27112380858594,27240238158379)⟩,⟨powerIntervalFromScaled (568704061865968597/500000000000000000:ℚ) (12082814885759,12086260517737), powerIntervalFromScaled (1224828146669345117/1000000000000000000:ℚ) (13471780475944,13477832159065)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3481803587130,3499092489174), powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199)⟩ ![
    ⟨⟨powerIntervalFromScaled (5245625161/3426329600:ℚ) (24667912836504,24773198717369), powerIntervalFromScaled (9916753669/6424368000:ℚ) (25101687844005,25210898021977)⟩,⟨powerIntervalFromScaled (922754354257850969/1000000000000000000:ℚ) (8884178667691,8885760478331), powerIntervalFromScaled (100076029348063703/100000000000000000:ℚ) (10011174381463,10011191230933)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62027952877/41115955200:ℚ) (23910209196824,24008727729422), powerIntervalFromScaled (39115285243/25697472000:ℚ) (24367273182615,24469860484718)⟩,⟨powerIntervalFromScaled (846983990289850969/1000000000000000000:ℚ) (7831664417817,7834545255390), powerIntervalFromScaled (92665653975473703/100000000000000000:ℚ) (8939525202924,8941033311566)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54847079153/34263296000:ℚ) (27112380858594,27240238158379), powerIntervalFromScaled (20753056393/12848736000:ℚ) (27633119803771,27765924379296)⟩,⟨powerIntervalFromScaled (1167201156466850969/1000000000000000000:ℚ) (12550745301589,12555043261466), powerIntervalFromScaled (125626292921253703/100000000000000000:ℚ) (13982899363655,13989965720330)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB2T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB2T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199), powerIntervalFromScaled (41/64:ℚ) (3873167421732,3890453522848)⟩ ![
    ⟨⟨powerIntervalFromScaled (9916753669/6424368000:ℚ) (25101687844005,25210898021977), powerIntervalFromScaled (79983681289/51394944000:ℚ) (25539459528054,25652666334535)⟩,⟨powerIntervalFromScaled (7373095555331671/7812500000000000:ℚ) (9183352655736,9184529983809), powerIntervalFromScaled (1023181958312942599/1000000000000000000:ℚ) (10342501303306,10343026213881)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39115285243/25697472000:ℚ) (24367273182615,24469860484718), powerIntervalFromScaled (18570870559/12092928000:ℚ) (24828911876247,24935650088054)⟩,⟨powerIntervalFromScaled (13598668202241467/15625000000000000:ℚ) (8151204710349,8153712415216), powerIntervalFromScaled (951480333664842599/1000000000000000000:ℚ) (9294179380772,9295203127767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20753056393/12848736000:ℚ) (27633119803771,27765924379296), powerIntervalFromScaled (167507664829/102789888000:ℚ) (28159095318061,28296944356872)⟩,⟨powerIntervalFromScaled (18701553547797717/15625000000000000:ℚ) (13022802295083,13027986792098), powerIntervalFromScaled (1287609760546642599/1000000000000000000:ℚ) (14498603270724,14506721999572)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3873167421732,3890453522848), powerIntervalFromScaled (21/32:ℚ) (4077158959393,4094368721398)⟩ ![
    ⟨⟨powerIntervalFromScaled (79983681289/51394944000:ℚ) (25539459528054,25652666334535), powerIntervalFromScaled (13438888871/8565824000:ℚ) (25981231801978,26098507971381)⟩,⟨powerIntervalFromScaled (482269043231034469/500000000000000000:ℚ) (9482500251300,9483258485988), powerIntervalFromScaled (261346895039201023/250000000000000000:ℚ) (10674013030667,10675062322564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18570870559/12092928000:ℚ) (24828911876247,24935650088054), powerIntervalFromScaled (159243658531/102789888000:ℚ) (25295130140204,25406101901937)⟩,⟨powerIntervalFromScaled (446741660640684469/500000000000000000:ℚ) (8472547661983,8474661139304), powerIntervalFromScaled (244036743303101023/250000000000000000:ℚ) (9650938703048,9651454692766)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167507664829/102789888000:ℚ) (28159095318061,28296944356872), powerIntervalFromScaled (28165146419/17131648000:ℚ) (28690312993423,28833304261767)⟩,⟨powerIntervalFromScaled (613250832731384469/500000000000000000:ℚ) (13498837772684,13504942445542), powerIntervalFromScaled (329716802298851023/250000000000000000:ℚ) (15018739969497,15027948178339)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4077158959393,4094368721398), powerIntervalFromScaled (43/64:ℚ) (4286713570445,4303795042731)⟩ ![
    ⟨⟨powerIntervalFromScaled (13438888871/8565824000:ℚ) (25981231801978,26098507971381), powerIntervalFromScaled (81282985163/51394944000:ℚ) (26427008551231,26548427218458)⟩,⟨powerIntervalFromScaled (985098517024067861/1000000000000000000:ℚ) (9781467937396,9781793160488), powerIntervalFromScaled (1067375583154010783/1000000000000000000:ℚ) (11005550068386,11007139327174)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159243658531/102789888000:ℚ) (25295130140204,25406101901937), powerIntervalFromScaled (321269834621/205579776000:ℚ) (25765932799396,25881221247914)⟩,⟨powerIntervalFromScaled (916488350846667861/1000000000000000000:ℚ) (8795535838960,8797234609632), powerIntervalFromScaled (1000654986099610783/1000000000000000000:ℚ) (10009626392790,10009640906976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28165146419/17131648000:ℚ) (28690312993423,28833304261767), powerIntervalFromScaled (170474092199/102789888000:ℚ) (29226778378408,29375010217285)⟩,⟨powerIntervalFromScaled (1256006636168567861/1000000000000000000:ℚ) (13978707593693,13985765512692), powerIntervalFromScaled (1350033883036710783/1000000000000000000:ℚ) (15543161107768,15553495315329)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4286713570445,4303795042731), powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640)⟩ ![
    ⟨⟨powerIntervalFromScaled (81282985163/51394944000:ℚ) (26427008551231,26548427218458), powerIntervalFromScaled (819326371/513949440:ℚ) (26876793633816,27002428331771)⟩,⟨powerIntervalFromScaled (25135903845808221/25000000000000000:ℚ) (10079985228095,10080106249170), powerIntervalFromScaled (217828886110317559/200000000000000000:ℚ) (11336956914901,11339100998089)⟩⟩,
    ⟨⟨powerIntervalFromScaled (321269834621/205579776000:ℚ) (25765932799396,25881221247914), powerIntervalFromScaled (16202617609/10278988800:ℚ) (26241324641782,26361013407230)⟩,⟨powerIntervalFromScaled (23483214466220721/25000000000000000:ℚ) (9120016386503,9121280583541), powerIntervalFromScaled (205000587619497559/200000000000000000:ℚ) (10369561061524,10370128180581)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170474092199/102789888000:ℚ) (29226778378408,29375010217285), powerIntervalFromScaled (42989326471/25697472000:ℚ) (29768496978874,29922068300148)⟩,⟨powerIntervalFromScaled (32135328413750721/25000000000000000:ℚ) (14462271349997,14470315019307), powerIntervalFromScaled (276221685477857559/200000000000000000:ℚ) (16071721999041,16083218136809)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB2T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640), powerIntervalFromScaled (89/128:ℚ) (4611513441070,4628301884962)⟩ ![
    ⟨⟨powerIntervalFromScaled (819326371/513949440:ℚ) (26876793633816,27002428331771), powerIntervalFromScaled (164514926137/102789888000:ℚ) (27103190498328,27230960910192)⟩,⟨powerIntervalFromScaled (519030194058160111/500000000000000000:ℚ) (10564254908273,10565128841047), powerIntervalFromScaled (543868580063171949/500000000000000000:ℚ) (11315437941867,11317545550450)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16202617609/10278988800:ℚ) (26241324641782,26361013407230), powerIntervalFromScaled (650887221919/411159552000:ℚ) (26480742992952,26602663431422)⟩,⟨powerIntervalFromScaled (487256744456460111/500000000000000000:ℚ) (9627180337748,9627730765674), powerIntervalFromScaled (512453706124671949/500000000000000000:ℚ) (10368140986144,10368705887480)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42989326471/25697472000:ℚ) (29768496978874,29922068300148), powerIntervalFromScaled (345397825453/205579776000:ℚ) (30041327943993,30197606275760)⟩,⟨powerIntervalFromScaled (663615361311060111/500000000000000000:ℚ) (15158902267117,15168408753463), powerIntervalFromScaled (692200848341571949/500000000000000000:ℚ) (16128068835609,16139690404109)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4611513441070,4628301884962), powerIntervalFromScaled (45/64:ℚ) (4722579849909,4739243077124)⟩ ![
    ⟨⟨powerIntervalFromScaled (164514926137/102789888000:ℚ) (27103190498328,27230960910192), powerIntervalFromScaled (27527429679/17131648000:ℚ) (27330590880695,27460515537833)⟩,⟨powerIntervalFromScaled (262047336817150911/250000000000000000:ℚ) (10716077961114,10717194912124), powerIntervalFromScaled (109832579454727717/100000000000000000:ℚ) (11477671864372,11480055973648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (650887221919/411159552000:ℚ) (26480742992952,26602663431422), powerIntervalFromScaled (326834869739/205579776000:ℚ) (26721310418964,26845483621486)⟩,⟨powerIntervalFromScaled (246486149182750911/250000000000000000:ℚ) (9793834310151,9794141323690), powerIntervalFromScaled (103682260291257717/100000000000000000:ℚ) (10545749244405,10546593780006)⟩⟩,
    ⟨⟨powerIntervalFromScaled (345397825453/205579776000:ℚ) (30041327943993,30197606275760), powerIntervalFromScaled (57813506523/34263296000:ℚ) (30315474258688,30474484541255)⟩,⟨powerIntervalFromScaled (335500772958775911/250000000000000000:ℚ) (15407482854494,15417523144243), powerIntervalFromScaled (139972269488947717/100000000000000000:ℚ) (16391033031354,16403243885752)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4722579849909,4739243077124), powerIntervalFromScaled (91/128:ℚ) (4835049562972,4851573509598)⟩ ![
    ⟨⟨powerIntervalFromScaled (27527429679/17131648000:ℚ) (27330590880695,27460515537833), powerIntervalFromScaled (165814230011/102789888000:ℚ) (27558995255625,27691092738472)⟩,⟨powerIntervalFromScaled (529130997482821569/500000000000000000:ℚ) (10867741578482,10869104534358), powerIntervalFromScaled (1108858666752811979/1000000000000000000:ℚ) (11639781596785,11642445452979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (326834869739/205579776000:ℚ) (26721310418964,26845483621486), powerIntervalFromScaled (656452257037/411159552000:ℚ) (26963027508183,27089474626533)⟩,⟨powerIntervalFromScaled (498666974396271569/500000000000000000:ℚ) (9960788457452,9960847345562), powerIntervalFromScaled (1048696855558911979/1000000000000000000:ℚ) (10723703198197,10724832440692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57813506523/34263296000:ℚ) (30315474258688,30474484541255), powerIntervalFromScaled (348364252823/205579776000:ℚ) (30590936599490,30752703843456)⟩,⟨powerIntervalFromScaled (678375166382471569/500000000000000000:ℚ) (15656925311347,15667507343996), powerIntervalFromScaled (1415019777251211979/1000000000000000000:ℚ) (16654938408308,16667747064255)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4835049562972,4851573509598), powerIntervalFromScaled (23/32:ℚ) (4948924597559,4965295025746)⟩ ![
    ⟨⟨powerIntervalFromScaled (165814230011/102789888000:ℚ) (27558995255625,27691092738472), powerIntervalFromScaled (41615970487/25697472000:ℚ) (27788404096191,27922693034098)⟩,⟨powerIntervalFromScaled (534139085402074663/500000000000000000:ℚ) (11019228452567,11020840316024), powerIntervalFromScaled (279833899810752633/250000000000000000:ℚ) (11801749173696,11804695935506)⟩⟩,
    ⟨⟨powerIntervalFromScaled (656452257037/411159552000:ℚ) (26963027508183,27089474626533), powerIntervalFromScaled (164808693649/102789888000:ℚ) (27205894846775,27334637093272)⟩,⟨powerIntervalFromScaled (504340698029974663/500000000000000000:ℚ) (10127831267390,10128025139961), powerIntervalFromScaled (265132501290102633/250000000000000000:ℚ) (10901984766426,10903403709926)⟩⟩,
    ⟨⟨powerIntervalFromScaled (348364252823/205579776000:ℚ) (30590936599490,30752703843456), powerIntervalFromScaled (87461866627/51394944000:ℚ) (30867715640393,31032264926414)⟩,⟨powerIntervalFromScaled (685736152595324663/500000000000000000:ℚ) (15907213283865,15918344928493), powerIntervalFromScaled (357573197118652633/250000000000000000:ℚ) (16919768184399,16933183085507)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB2T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4948924597559,4965295025746), powerIntervalFromScaled (93/128:ℚ) (5064206951777,5080409451187)⟩ ![
    ⟨⟨powerIntervalFromScaled (41615970487/25697472000:ℚ) (27788404096191,27922693034098), powerIntervalFromScaled (11140902259/6852659200:ℚ) (28018817873835,28155316944923)⟩,⟨powerIntervalFromScaled (1078237716218193197/1000000000000000000:ℚ) (11170521488609,11172385078901), powerIntervalFromScaled (1129756416550169129/1000000000000000000:ℚ) (11963556842205,11966789581242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164808693649/102789888000:ℚ) (27205894846775,27334637093272), powerIntervalFromScaled (132403458431/82231910400:ℚ) (27449913018724,27580971666032)⟩,⟨powerIntervalFromScaled (1019986791276593197/1000000000000000000:ℚ) (10295075754941,10295526947905), powerIntervalFromScaled (1072321888661069129/1000000000000000000:ℚ) (11080576095431,11082289655779)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87461866627/51394944000:ℚ) (30867715640393,31032264926414), powerIntervalFromScaled (117110226731/68526592000:ℚ) (31145812052866,31313168531425)⟩,⟨powerIntervalFromScaled (1386168870638393197/1000000000000000000:ℚ) (16158330608477,16170019663911), powerIntervalFromScaled (1445541575200369129/1000000000000000000:ℚ) (17185505766495,17199535284472)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (5064206951777,5080409451187), powerIntervalFromScaled (47/64:ℚ) (5180898604923,5196918594158)⟩ ![
    ⟨⟨powerIntervalFromScaled (11140902259/6852659200:ℚ) (28018817873835,28155316944923), powerIntervalFromScaled (83881592911/51394944000:ℚ) (28250237058383,28388964989394)⟩,⟨powerIntervalFromScaled (544070237219448249/500000000000000000:ℚ) (11321603800540,11323721853928), powerIntervalFromScaled (1140120945194459487/1000000000000000000:ℚ) (12125187057658,12128708758894)⟩⟩,
    ⟨⟨powerIntervalFromScaled (132403458431/82231910400:ℚ) (27449913018724,27580971666032), powerIntervalFromScaled (332399904857/205579776000:ℚ) (27695082605847,27828478986781)⟩,⟨powerIntervalFromScaled (515624994463898249/500000000000000000:ℚ) (10462563697716,10463276695541), powerIntervalFromScaled (1084072344933159487/1000000000000000000:ℚ) (11259459553235,11261472568258)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117110226731/68526592000:ℚ) (31145812052866,31313168531425), powerIntervalFromScaled (176406946939/102789888000:ℚ) (31425226505880,31595415397061)⟩,⟨powerIntervalFromScaled (700419946170998249/500000000000000000:ℚ) (16410261307149,16422515502131), powerIntervalFromScaled (1460765985961159487/1000000000000000000:ℚ) (17452134745822,17466787180619)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5180898604923,5196918594158), powerIntervalFromScaled (95/128:ℚ) (5299001517864,5314824245869)⟩ ![
    ⟨⟨powerIntervalFromScaled (83881592911/51394944000:ℚ) (28250237058383,28388964989394), powerIntervalFromScaled (168412837759/102789888000:ℚ) (28482662118056,28623637684210)⟩,⟨powerIntervalFromScaled (1097986290455898739/1000000000000000000:ℚ) (11472458706801,11474833877024), powerIntervalFromScaled (1150429013642438213/1000000000000000000:ℚ) (12286622479569,12290436041781)⟩⟩,
    ⟨⟨powerIntervalFromScaled (332399904857/205579776000:ℚ) (27695082605847,27828478986781), powerIntervalFromScaled (667582327273/411159552000:ℚ) (27941404187816,28077159695143)⟩,⟨powerIntervalFromScaled (1042470845202298739/1000000000000000000:ℚ) (10630278203281,10631257415465), powerIntervalFromScaled (1095781214735738213/1000000000000000000:ℚ) (11438617724042,11440934953818)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176406946939/102789888000:ℚ) (31425226505880,31595415397061), powerIntervalFromScaled (354297107563/205579776000:ℚ) (31705959665925,31879006259182)⟩,⟨powerIntervalFromScaled (1415485235205598739/1000000000000000000:ℚ) (16662989582872,16675816576233), powerIntervalFromScaled (1475965871139638213/1000000000000000000:ℚ) (17719638893538,17734922473499)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5299001517864,5314824245869), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (168412837759/102789888000:ℚ) (28482662118056,28623637684210), powerIntervalFromScaled (1761067601/1070728000:ℚ) (28716093519484,28859335544331)⟩,⟨powerIntervalFromScaled (276943752745226279/250000000000000000:ℚ) (11623069726336,11625704585075), powerIntervalFromScaled (145085056533136823/125000000000000000:ℚ) (12447845967655,12451954203879)⟩⟩,
    ⟨⟨powerIntervalFromScaled (667582327273/411159552000:ℚ) (27941404187816,28077159695143), powerIntervalFromScaled (20948901401/12848736000:ℚ) (28188878342169,28327014428419)⟩,⟨powerIntervalFromScaled (263412304489226279/250000000000000000:ℚ) (10798202591858,10799452353212), powerIntervalFromScaled (138431042584236823/125000000000000000:ℚ) (11618033402957,11620659530074)⟩⟩,
    ⟨⟨powerIntervalFromScaled (354297107563/205579776000:ℚ) (31705959665925,31879006259182), powerIntervalFromScaled (3706045013/2141456000:ℚ) (31988012197030,32163941850965)⟩,⟨powerIntervalFromScaled (357526191441951279/250000000000000000:ℚ) (16916499815329,16929907196162), powerIntervalFromScaled (186392635366061823/125000000000000000:ℚ) (17988002156489,18003925038497)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB2T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB2T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB2T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB2T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (97/128:ℚ) (5539448876626,5554832157213)⟩ ![
    ⟨⟨powerIntervalFromScaled (1761067601/1070728000:ℚ) (28716093519484,28859335544331), powerIntervalFromScaled (169712141633/102789888000:ℚ) (28950531727713,29096059082992)⟩,⟨powerIntervalFromScaled (1117506484411647203/1000000000000000000:ℚ) (11773420574709,11776317612059), powerIntervalFromScaled (585437546649044931/500000000000000000:ℚ) (12608840578042,12613246216023)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20948901401/12848736000:ℚ) (28188878342169,28327014428419), powerIntervalFromScaled (673147362391/411159552000:ℚ) (28437505644332,28578043821600)⟩,⟨powerIntervalFromScaled (1064784966680147203/1000000000000000000:ℚ) (10966320391100,10967844962033), powerIntervalFromScaled (559536783579444931/500000000000000000:ℚ) (11797689590911,11800629220733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3706045013/2141456000:ℚ) (31988012197030,32163941850965), powerIntervalFromScaled (357263534933/205579776000:ℚ) (32271384760781,32450222902918)⟩,⟨powerIntervalFromScaled (1444698352166247203/1000000000000000000:ℚ) (17170776556705,17184771844541), powerIntervalFromScaled (753145737645344931/500000000000000000:ℚ) (18257208653099,18273778922724)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5539448876626,5554832157213), powerIntervalFromScaled (49/64:ℚ) (5661797155257,5676937917109)⟩ ![
    ⟨⟨powerIntervalFromScaled (169712141633/102789888000:ℚ) (28950531727713,29096059082992), powerIntervalFromScaled (17036179357/10278988800:ℚ) (29185977206222,29333808811715)⟩,⟨powerIntervalFromScaled (1127180560796835179/1000000000000000000:ℚ) (11923495160364,11926656785311), powerIntervalFromScaled (590506385401631303/500000000000000000:ℚ) (12769589559590,12774295242240)⟩⟩,
    ⟨⟨powerIntervalFromScaled (673147362391/411159552000:ℚ) (28437505644332,28578043821600), powerIntervalFromScaled (13518597599/8223191040:ℚ) (28687286667630,28830248507390)⟩,⟨powerIntervalFromScaled (1075877952458735179/1000000000000000000:ℚ) (11134615331106,11136418897917), powerIntervalFromScaled (565328370185381303/500000000000000000:ℚ) (11977569489802,11980827150744)⟩⟩,
    ⟨⟨powerIntervalFromScaled (357263534933/205579776000:ℚ) (32271384760781,32450222902918), powerIntervalFromScaled (179373374309/102789888000:ℚ) (32556078016341,32737850142906)⟩,⟨powerIntervalFromScaled (1459265864103635179/1000000000000000000:ℚ) (17425804527662,17440395172645), powerIntervalFromScaled (760708451961181303/500000000000000000:ℚ) (18527242669425,18544468341084)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5661797155257,5676937917109), powerIntervalFromScaled (99/128:ℚ) (5785564359981,5800447186901)⟩ ![
    ⟨⟨powerIntervalFromScaled (17036179357/10278988800:ℚ) (29185977206222,29333808811715), powerIntervalFromScaled (57003815169/34263296000:ℚ) (29422430416929,29572585240320)⟩,⟨powerIntervalFromScaled (1136797091802561131/1000000000000000000:ℚ) (12073277581032,12076706121927), powerIntervalFromScaled (1191093320630823367/1000000000000000000:ℚ) (12930076350359,12935084636215)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13518597599/8223191040:ℚ) (28687286667630,28830248507390), powerIntervalFromScaled (39924258677/24185856000:ℚ) (28938221983310,29083629116223)⟩,⟨powerIntervalFromScaled (1086928037943361131/1000000000000000000:ℚ) (11303071339608,11305158014776), powerIntervalFromScaled (1142197708221123367/1000000000000000000:ℚ) (12157656497817,12161236641616)⟩⟩,
    ⟨⟨powerIntervalFromScaled (179373374309/102789888000:ℚ) (32556078016341,32737850142906), powerIntervalFromScaled (120076654101/68526592000:ℚ) (32842092620473,33026824296171)⟩,⟨powerIntervalFromScaled (1473807172814461131/1000000000000000000:ℚ) (17681568613453,17696761996517), powerIntervalFromScaled (1536517226215923367/1000000000000000000:ℚ) (18798088655355,18815977672464)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5785564359981,5800447186901), powerIntervalFromScaled (25/32:ℚ) (5910752364773,5925361677531)⟩ ![
    ⟨⟨powerIntervalFromScaled (57003815169/34263296000:ℚ) (29422430416929,29572585240320), powerIntervalFromScaled (42915274361/25697472000:ℚ) (29659891820205,29812388876941)⟩,⟨powerIntervalFromScaled (1146355930679406661/1000000000000000000:ℚ) (12222752120253,12226449825286), powerIntervalFromScaled (1201116580383402611/1000000000000000000:ℚ) (13090284574195,13095597937878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39924258677/24185856000:ℚ) (28938221983310,29083629116223), powerIntervalFromScaled (170373728767/102789888000:ℚ) (29190312160549,29338186276276)⟩,⟨powerIntervalFromScaled (1097935087317506661/1000000000000000000:ℚ) (11471672537382,11474046359862), powerIntervalFromScaled (1153696320316902611/1000000000000000000:ℚ) (12337934204938,12341841206929)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120076654101/68526592000:ℚ) (32842092620473,33026824296171), powerIntervalFromScaled (90428293997/51394944000:ℚ) (33129429227550,33317146085349)⟩,⟨powerIntervalFromScaled (1488322151033806661/1000000000000000000:ℚ) (17938053860187,17953857293239), powerIntervalFromScaled (1551592301224202611/1000000000000000000:ℚ) (19069731220922,19088291456051)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB2T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5910752364773,5925361677531), powerIntervalFromScaled (101/128:ℚ) (6037363027211,6051683084800)⟩ ![
    ⟨⟨powerIntervalFromScaled (42915274361/25697472000:ℚ) (29659891820205,29812388876941), powerIntervalFromScaled (172310749381/102789888000:ℚ) (29898361874886,30053220228033)⟩,⟨powerIntervalFromScaled (1444821165288361/1250000000000000:ℚ) (12371903244022,12375872281706), powerIntervalFromScaled (1211082389380213563/1000000000000000000:ℚ) (13250198037429,13255818870106)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170373728767/102789888000:ℚ) (29190312160549,29338186276276), powerIntervalFromScaled (684277432627/411159552000:ℚ) (29443557766478,29593920613492)⟩,⟨powerIntervalFromScaled (1386123707831361/1250000000000000:ℚ) (11640403233799,11643068169320), powerIntervalFromScaled (1165152427926113563/1000000000000000000:ℚ) (12518386388624,12522624548019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (90428293997/51394944000:ℚ) (33129429227550,33317146085349), powerIntervalFromScaled (363196389673/205579776000:ℚ) (33418088489581,33608816230494)⟩,⟨powerIntervalFromScaled (939256670603243/625000000000000:ℚ) (18195245471201,18211666197300), powerIntervalFromScaled (1566641989626313563/1000000000000000000:ℚ) (19342155132766,19361394387803)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (6037363027211,6051683084800), powerIntervalFromScaled (51/64:ℚ) (6165398188780,6179413089650)⟩ ![
    ⟨⟨powerIntervalFromScaled (172310749381/102789888000:ℚ) (29898361874886,30053220228033), powerIntervalFromScaled (1695690209/1007744000:ℚ) (30137841038281,30295079798387)⟩,⟨powerIntervalFromScaled (23305999055637183/20000000000000000:ℚ) (12520715597562,12524958057208), powerIntervalFromScaled (1220990588623142741/1000000000000000000:ℚ) (13409800725700,13415731335549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (684277432627/411159552000:ℚ) (29443557766478,29593920613492), powerIntervalFromScaled (343529975093/205579776000:ℚ) (29697959366193,29850832751593)⟩,⟨powerIntervalFromScaled (22396390838821183/20000000000000000:ℚ) (11809247922583,11812207863948), powerIntervalFromScaled (1176565883943742741/1000000000000000000:ℚ) (12698997009648,12703570549824)⟩⟩,
    ⟨⟨powerIntervalFromScaled (363196389673/205579776000:ℚ) (33418088489581,33608816230494), powerIntervalFromScaled (3575290229/2015488000:ℚ) (33708071056226,33901835449092)⟩,⟨powerIntervalFromScaled (30345452285027183/20000000000000000:ℚ) (18453128803594,18470173997131), powerIntervalFromScaled (1581666153693642741/1000000000000000000:ℚ) (19615345310705,19635271317012)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6165398188780,6179413089650), powerIntervalFromScaled (103/128:ℚ) (6294859675173,6308553358439)⟩ ![
    ⟨⟨powerIntervalFromScaled (1695690209/1007744000:ℚ) (30137841038281,30295079798387), powerIntervalFromScaled (34722010651/20557977600:ℚ) (30378329766184,30537968091142)⟩,⟨powerIntervalFromScaled (1174684850150292409/1000000000000000000:ℚ) (12669174002191,12673691894397), powerIntervalFromScaled (61542051038183409/50000000000000000:ℚ) (13569076800880,13575319413556)⟩⟩,
    ⟨⟨powerIntervalFromScaled (343529975093/205579776000:ℚ) (29697959366193,29850832751593), powerIntervalFromScaled (137968493549/82231910400:ℚ) (29953517522769,30108923312100)⟩,⟨powerIntervalFromScaled (1130696682941492409/1000000000000000000:ℚ) (11978191277709,11981450045092), powerIntervalFromScaled (59396827142973409/50000000000000000:ℚ) (12879750208110,12884663276884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3575290229/2015488000:ℚ) (33708071056226,33901835449092), powerIntervalFromScaled (366162817043/205579776000:ℚ) (33999377574814,34196204456089)⟩,⟨powerIntervalFromScaled (1531707851944792409/1000000000000000000:ℚ) (18711689364851,18729366131737), powerIntervalFromScaled (79833232862918409/50000000000000000:ℚ) (19889286824444,19909907243020)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6294859675173,6308553358439), powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212)⟩ ![
    ⟨⟨powerIntervalFromScaled (34722010651/20557977600:ℚ) (30378329766184,30537968091142), powerIntervalFromScaled (21782463149/12848736000:ℚ) (30619828512885,30781885607794)⟩,⟨powerIntervalFromScaled (296002870903981493/250000000000000000:ℚ) (12817263452307,12822058709433), powerIntervalFromScaled (1240633530069815963/1000000000000000000:ℚ) (13728010598094,13734567357197)⟩⟩,
    ⟨⟨powerIntervalFromScaled (137968493549/82231910400:ℚ) (29953517522769,30108923312100), powerIntervalFromScaled (86578123163/51394944000:ℚ) (30210232797282,30368192914345)⟩,⟨powerIntervalFromScaled (285382564818606493/250000000000000000:ℚ) (12147218149449,12150779490706), powerIntervalFromScaled (1199264260724915963/1000000000000000000:ℚ) (13060630299563,13065886969486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (366162817043/205579776000:ℚ) (33999377574814,34196204456089), powerIntervalFromScaled (45955753841/25697472000:ℚ) (34292008690361,34491923963903)⟩,⟨powerIntervalFromScaled (386529066119731493/250000000000000000:ℚ) (18970912809595,18989228187442), powerIntervalFromScaled (1611637365680715963/1000000000000000000:ℚ) (20163964890361,20185287312005)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB2T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB2T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212), powerIntervalFromScaled (105/128:ℚ) (6558068847938,6571071281957)⟩ ![
    ⟨⟨powerIntervalFromScaled (21782463149/12848736000:ℚ) (30619828512885,30781885607794), powerIntervalFromScaled (58303119043/34263296000:ℚ) (30862337731182,31026832848210)⟩,⟨powerIntervalFromScaled (1193279713893491067/1000000000000000000:ℚ) (12964969112472,12970043589131), powerIntervalFromScaled (1250367962395759363/1000000000000000000:ℚ) (13886586622862,13893459590408)⟩⟩,
    ⟨⟨powerIntervalFromScaled (86578123163/51394944000:ℚ) (30210232797282,30368192914345), powerIntervalFromScaled (695407502863/411159552000:ℚ) (30468105748816,30628642175494)⟩,⟨powerIntervalFromScaled (1152320142333191067/1000000000000000000:ℚ) (12316313560595,12320181151563), powerIntervalFromScaled (1210548895124159363/1000000000000000000:ℚ) (13241621771327,13247226039969)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45955753841/25697472000:ℚ) (34292008690361,34491923963903), powerIntervalFromScaled (123043081471/68526592000:ℚ) (34585965045590,34788994682447)⟩,⟨powerIntervalFromScaled (1560497731641091067/1000000000000000000:ℚ) (19230784936453,19249745894757), powerIntervalFromScaled (1626584145819459363/1000000000000000000:ℚ) (20439364868444,20461396813920)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6558068847938,6571071281957), powerIntervalFromScaled (53/64:ℚ) (6691820109273,6704452198860)⟩ ![
    ⟨⟨powerIntervalFromScaled (58303119043/34263296000:ℚ) (30862337731182,31026832848210), powerIntervalFromScaled (87779504533/51394944000:ℚ) (31105857872389,31272810310637)⟩,⟨powerIntervalFromScaled (60124470155247833/50000000000000000:ℚ) (13112276314597,13117631788138), powerIntervalFromScaled (630022082575289839/500000000000000000:ℚ) (14044789548312,14051980705202)⟩⟩,
    ⟨⟨powerIntervalFromScaled (695407502863/411159552000:ℚ) (30468105748816,30628642175494), powerIntervalFromScaled (349095010211/205579776000:ℚ) (30727136934484,30890271710557)⟩,⟨powerIntervalFromScaled (58153310243417833/50000000000000000:ℚ) (12485462702786,12489640147594), powerIntervalFromScaled (610895152571289839/500000000000000000:ℚ) (13422709278894,13428665069136)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123043081471/68526592000:ℚ) (34585965045590,34788994682447), powerIntervalFromScaled (185306229049/102789888000:ℚ) (34881247280943,35087417319144)⟩,⟨powerIntervalFromScaled (78742606727287833/50000000000000000:ℚ) (19491291685022,19510905125354), powerIntervalFromScaled (820752433000639839/500000000000000000:ℚ) (20715472259284,20738221179486)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6691820109273,6704452198860), powerIntervalFromScaled (107/128:ℚ) (6827004845893,6839249904553)⟩ ![
    ⟨⟨powerIntervalFromScaled (87779504533/51394944000:ℚ) (31105857872389,31272810310637), powerIntervalFromScaled (176208661003/102789888000:ℚ) (31350389386346,31519818491716)⟩,⟨powerIntervalFromScaled (1211640414752362743/1000000000000000000:ℚ) (13259170555207,13264808726203), powerIntervalFromScaled (1269661987268993063/1000000000000000000:ℚ) (14202604212496,14210115458989)⟩⟩,
    ⟨⟨powerIntervalFromScaled (349095010211/205579776000:ℚ) (30727136934484,30890271710557), powerIntervalFromScaled (700972537981/411159552000:ℚ) (30987326909440,31153082132408)⟩,⟨powerIntervalFromScaled (1173768320961862743/1000000000000000000:ℚ) (12654650932987,12659141764365), powerIntervalFromScaled (1232988351338193063/1000000000000000000:ℚ) (13603877642484,13610188802812)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185306229049/102789888000:ℚ) (34881247280943,35087417319144), powerIntervalFromScaled (372095671783/205579776000:ℚ) (35177856034603,35387192578953)⟩,⟨powerIntervalFromScaled (1589179355607762743/1000000000000000000:ℚ) (19752419132925,19772691889114), powerIntervalFromScaled (1656399395992693063/1000000000000000000:ℚ) (20992272701211,21015745977331)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6827004845893,6839249904553), powerIntervalFromScaled (27/32:ℚ) (6963624808685,6975465996348)⟩ ![
    ⟨⟨powerIntervalFromScaled (176208661003/102789888000:ℚ) (31350389386346,31519818491716), powerIntervalFromScaled (2947638549/1713164800:ℚ) (31595932721432,31767857886491)⟩,⟨powerIntervalFromScaled (305183153423108097/250000000000000000:ℚ) (13405637492816,13411559985551), powerIntervalFromScaled (1279221279182592283/1000000000000000000:ℚ) (14360015615793,14367848771982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (700972537981/411159552000:ℚ) (30987326909440,31153082132408), powerIntervalFromScaled (35187752777/20557977600:ℚ) (31248676226896,31417074051799)⟩,⟨powerIntervalFromScaled (296106591500458097/250000000000000000:ℚ) (12823863770101,12828671449686), powerIntervalFromScaled (1244142895713392283/1000000000000000000:ℚ) (13785111843725,13791782148520)⟩⟩,
    ⟨⟨powerIntervalFromScaled (372095671783/205579776000:ℚ) (35177856034603,35387192578953), powerIntervalFromScaled (31131573789/17131648000:ℚ) (35475791942511,35688321164377)⟩,⟨powerIntervalFromScaled (400869819629533097/250000000000000000:ℚ) (20014153492993,20035092331313), powerIntervalFromScaled (1671267606971192283/1000000000000000000:ℚ) (21269751967484,21293956911178)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB2T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6963624808685,6975465996348), powerIntervalFromScaled (109/128:ℚ) (7101681734355,7113102058476)⟩ ![
    ⟨⟨powerIntervalFromScaled (2947638549/1713164800:ℚ) (31595932721432,31767857886491), powerIntervalFromScaled (177507964877/102789888000:ℚ) (31842488324574,32016928988421)⟩,⟨powerIntervalFromScaled (307441466527729989/250000000000000000:ℚ) (13551662945366,13557871308324), powerIntervalFromScaled (257744378558300247/200000000000000000:ℚ) (14517008918390,14525165724677)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35187752777/20557977600:ℚ) (31248676226896,31417074051799), powerIntervalFromScaled (706537573099/411159552000:ℚ) (31511185438134,31682248077377)⟩,⟨powerIntervalFromScaled (298760054164329989/250000000000000000:ℚ) (12993086891680,12998214810332), powerIntervalFromScaled (251050760337420247/200000000000000000:ℚ) (13966397022432,13973430172272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31131573789/17131648000:ℚ) (35475791942511,35688321164377), powerIntervalFromScaled (375062099153/205579776000:ℚ) (35775055638378,35990803775493)⟩,⟨powerIntervalFromScaled (404437947054704989/250000000000000000:ℚ) (20276481110507,20298092729868), powerIntervalFromScaled (337221874299740247/200000000000000000:ℚ) (21547895963604,21572839817162)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7101681734355,7113102058476), powerIntervalFromScaled (55/64:ℚ) (7241177345675,7252159662312)⟩ ![
    ⟨⟨powerIntervalFromScaled (177507964877/102789888000:ℚ) (31842488324574,32016928988421), powerIntervalFromScaled (89078808407/51394944000:ℚ) (32090056641255,32267032289391)⟩,⟨powerIntervalFromScaled (154842504937267259/125000000000000000:ℚ) (13697232887761,13703728594119), powerIntervalFromScaled (259632736287524201/200000000000000000:ℚ) (14673569437849,14682051555422)⟩⟩,
    ⟨⟨powerIntervalFromScaled (706537573099/411159552000:ℚ) (31511185438134,31682248077377), powerIntervalFromScaled (354660045329/205579776000:ℚ) (31774855092519,31948604815700)⟩,⟨powerIntervalFromScaled (150701218856767259/125000000000000000:ℚ) (13162306130766,13167757608879), powerIntervalFromScaled (253264186813704201/200000000000000000:ℚ) (14147718473522,14155118095477)⟩⟩,
    ⟨⟨powerIntervalFromScaled (375062099153/205579776000:ℚ) (35775055638378,35990803775493), powerIntervalFromScaled (188272656419/102789888000:ℚ) (36075647753707,36294641109958)⟩,⟨powerIntervalFromScaled (203999596359817259/125000000000000000:ℚ) (20539388460542,20561679492674), powerIntervalFromScaled (340184912698864201/200000000000000000:ℚ) (21826690724684,21852380661200)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7241177345675,7252159662312), powerIntervalFromScaled (111/128:ℚ) (7382113351720,7392640366591)⟩ ![
    ⟨⟨powerIntervalFromScaled (89078808407/51394944000:ℚ) (32090056641255,32267032289391), powerIntervalFromScaled (59602422917/34263296000:ℚ) (32338638115528,32518168279720)⟩,⟨powerIntervalFromScaled (1247655002625399521/1000000000000000000:ℚ) (13842333449487,13849117897602), powerIntervalFromScaled (52301859995103037/40000000000000000:ℚ) (14829682646745,14838491658055)⟩⟩,
    ⟨⟨powerIntervalFromScaled (354660045329/205579776000:ℚ) (31774855092519,31948604815700), powerIntervalFromScaled (712102608217/411159552000:ℚ) (32039685737519,32216144871249)⟩,⟨powerIntervalFromScaled (1216134847751799521/1000000000000000000:ℚ) (13331507472841,13337285760659), powerIntervalFromScaled (51093766361219037/40000000000000000:ℚ) (14329061644010,14336831291940)⟩⟩,
    ⟨⟨powerIntervalFromScaled (188272656419/102789888000:ℚ) (36075647753707,36294641109958), powerIntervalFromScaled (126009508841/68526592000:ℚ) (36377568917806,36599833863038)⟩,⟨powerIntervalFromScaled (1646214113870599521/1000000000000000000:ℚ) (20802862145410,20825839155057), powerIntervalFromScaled (68628522328375037/40000000000000000:ℚ) (22106122412932,22132565536471)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7382113351720,7392640366591), powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633)⟩ ![
    ⟨⟨powerIntervalFromScaled (59602422917/34263296000:ℚ) (32338638115528,32518168279720), powerIntervalFromScaled (11216057543/6424368000:ℚ) (32588233190019,32770337448177)⟩,⟨powerIntervalFromScaled (1256510625521044223/1000000000000000000:ℚ) (13986950912280,13994025426182), powerIntervalFromScaled (32921755106439683/25000000000000000:ℚ) (14985334170386,14994471579629)⟩⟩,
    ⟨⟨powerIntervalFromScaled (712102608217/411159552000:ℚ) (32039685737519,32216144871249), powerIntervalFromScaled (44680320361/25697472000:ℚ) (32305677918713,32484868846446)⟩,⟨powerIntervalFromScaled (1226615387720144223/1000000000000000000:ℚ) (13500677052877,13506785330805), powerIntervalFromScaled (32208083602112183/25000000000000000:ℚ) (14510412130124,14518555284980)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126009508841/68526592000:ℚ) (36377568917806,36599833863038), powerIntervalFromScaled (23719483763/12848736000:ℚ) (36680819757806,36906382727618)⟩,⟨powerIntervalFromScaled (1660403705748844223/1000000000000000000:ℚ) (21066888892146,21090558377252), powerIntervalFromScaled (43261868305042183/25000000000000000:ℚ) (22386177315182,22413380660958)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB2T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB2T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB2T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633), powerIntervalFromScaled (113/128:ℚ) (7668313317192,7677877249541)⟩ ![
    ⟨⟨powerIntervalFromScaled (11216057543/6424368000:ℚ) (32588233190019,32770337448177), powerIntervalFromScaled (1440852581/822319104:ℚ) (32838842305947,33023540281986)⟩,⟨powerIntervalFromScaled (1265306779448410971/1000000000000000000:ℚ) (14131071707896,14138437537782), powerIntervalFromScaled (663067326043792781/500000000000000000:ℚ) (15140509784592,15149977018187)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44680320361/25697472000:ℚ) (32305677918713,32484868846446), powerIntervalFromScaled (143533528667/82231910400:ℚ) (32572832179808,32754777341670)⟩,⟨powerIntervalFromScaled (1237051252317810971/1000000000000000000:ℚ) (13669801152495,13676242531418), powerIntervalFromScaled (649629179027992781/500000000000000000:ℚ) (14691755674511,14700275744640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23719483763/12848736000:ℚ) (36680819757806,36906382727618), powerIntervalFromScaled (380994953893/205579776000:ℚ) (36985400898677,37214288394221)⟩,⟨powerIntervalFromScaled (1674565436227110971/1000000000000000000:ℚ) (21331455550120,21355823942021), powerIntervalFromScaled (872604731655542781/500000000000000000:ℚ) (22666841840520,22694812375062)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7668313317192,7677877249541), powerIntervalFromScaled (57/64:ℚ) (7813580628345,7822636484416)⟩ ![
    ⟨⟨powerIntervalFromScaled (1440852581/822319104:ℚ) (32838842305947,33023540281986), powerIntervalFromScaled (30126037427/17131648000:ℚ) (33090465903122,33277777266841)⟩,⟨powerIntervalFromScaled (39813854277612253/31250000000000000:ℚ) (14274682415936,14282340738664), powerIntervalFromScaled (166917462777209419/125000000000000000:ℚ) (15295195413557,15304993820632)⟩⟩,
    ⟨⟨powerIntervalFromScaled (143533528667/82231910400:ℚ) (32572832179808,32754777341670), powerIntervalFromScaled (360225080447/205579776000:ℚ) (32841149062652,33025870955269)⟩,⟨powerIntervalFromScaled (19491286316713939/15625000000000000:ℚ) (13838866197198,13845643718799), powerIntervalFromScaled (163768633882559419/125000000000000000:ℚ) (14873078163539,14881978484983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (380994953893/205579776000:ℚ) (36985400898677,37214288394221), powerIntervalFromScaled (63746361263/34263296000:ℚ) (37291312963240,37523551551027)⟩,⟨powerIntervalFromScaled (52771849879893503/31250000000000000:ℚ) (21596549088681,21621622752294), powerIntervalFromScaled (219989641329534419/125000000000000000:ℚ) (22948102517984,22976847139311)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7813580628345,7822636484416), powerIntervalFromScaled (115/128:ℚ) (7960295038112,7968824932549)⟩ ![
    ⟨⟨powerIntervalFromScaled (30126037427/17131648000:ℚ) (33090465903122,33277777266841), powerIntervalFromScaled (181405876499/102789888000:ℚ) (33343104419964,33533048886912)⟩,⟨powerIntervalFromScaled (1282720171493581819/1000000000000000000:ℚ) (14417769761736,14425721681316), powerIntervalFromScaled (268897042962672539/200000000000000000:ℚ) (15449377127759,15459507980628)⟩⟩,
    ⟨⟨powerIntervalFromScaled (360225080447/205579776000:ℚ) (32841149062652,33025870955269), powerIntervalFromScaled (723232678453/411159552000:ℚ) (33110629107246,33298150283577)⟩,⟨powerIntervalFromScaled (1257788487446581819/1000000000000000000:ℚ) (14007858753729,14014975390803), powerIntervalFromScaled (264199070895972539/200000000000000000:ℚ) (15054365624679,15063649461482)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63746361263/34263296000:ℚ) (37291312963240,37523551551027), powerIntervalFromScaled (383961381263/205579776000:ℚ) (37598556572191,37834172883891)⟩,⟨powerIntervalFromScaled (1702804877505381819/1000000000000000000:ℚ) (21862156594895,21887941828909), powerIntervalFromScaled (354919522902252539/200000000000000000:ℚ) (23229945994324,23259471532120)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7960295038112,7968824932549), powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615)⟩ ![
    ⟨⟨powerIntervalFromScaled (181405876499/102789888000:ℚ) (33343104419964,33533048886912), powerIntervalFromScaled (45513882109/25697472000:ℚ) (33596758293507,33789355624859)⟩,⟨powerIntervalFromScaled (258267431623259813/200000000000000000:ℚ) (14560320614339,14568567162430), powerIntervalFromScaled (21149547677078873/15625000000000000:ℚ) (15603041141950,15613505636601)⟩⟩,
    ⟨⟨powerIntervalFromScaled (723232678453/411159552000:ℚ) (33110629107246,33298150283577), powerIntervalFromScaled (10676694059/6046464000:ℚ) (33381272851761,33571615920928)⟩,⟨powerIntervalFromScaled (253617925368899813/200000000000000000:ℚ) (14176765527490,14184224184268), powerIntervalFromScaled (41618658779373371/31250000000000000:ℚ) (15235604223984,15245274768494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (383961381263/205579776000:ℚ) (37598556572191,37834172883891), powerIntervalFromScaled (96361148737/51394944000:ℚ) (37907132344108,38146153076354)⟩,⟨powerIntervalFromScaled (343376474667799813/200000000000000000:ℚ) (22128265271362,22154768308428), powerIntervalFromScaled (55914087390079621/31250000000000000:ℚ) (23512359031829,23542672247613)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB2T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615), powerIntervalFromScaled (117/128:ℚ) (8258071716916,8265495451868)⟩ ![
    ⟨⟨powerIntervalFromScaled (45513882109/25697472000:ℚ) (33596758293507,33789355624859), powerIntervalFromScaled (60901726791/34263296000:ℚ) (33851427959410,34046697961840)⟩,⟨powerIntervalFromScaled (324973543184749377/250000000000000000:ℚ) (14702321984497,14710864120901), powerIntervalFromScaled (1362597074505482257/1000000000000000000:ℚ) (15756173813198,15766973069777)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10676694059/6046464000:ℚ) (33381272851761,33571615920928), powerIntervalFromScaled (728797713571/411159552000:ℚ) (33653080832548,33846268459667)⟩,⟨powerIntervalFromScaled (319586407141099377/250000000000000000:ℚ) (14345573360052,14353376872516), powerIntervalFromScaled (1342554124288182257/1000000000000000000:ℚ) (15416780263639,15426840636819)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96361148737/51394944000:ℚ) (37907132344108,38146153076354), powerIntervalFromScaled (128975936211/68526592000:ℚ) (38217040895470,38459492809668)⟩,⟨powerIntervalFromScaled (432732894449774377/250000000000000000:ℚ) (22394862434059,22422089440983), powerIntervalFromScaled (1803876559288282257/1000000000000000000:ℚ) (23795328506238,23826436093543)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8258071716916,8265495451868), powerIntervalFromScaled (59/64:ℚ) (8409137236893,8415980486319)⟩ ![
    ⟨⟨powerIntervalFromScaled (60901726791/34263296000:ℚ) (33851427959410,34046697961840), powerIntervalFromScaled (18335483231/10278988800:ℚ) (34107113851966,34305076377522)⟩,⟨powerIntervalFromScaled (1308391092479292689/1000000000000000000:ℚ) (14843761022765,14852599635925), powerIntervalFromScaled (342890787076824899/250000000000000000:ℚ) (15908761638984,15919896702283)⟩⟩,
    ⟨⟨powerIntervalFromScaled (728797713571/411159552000:ℚ) (33653080832548,33846268459667), powerIntervalFromScaled (73158023113/41115955200:ℚ) (33926053584152,34122108490171)⟩,⟨powerIntervalFromScaled (1288556379793092689/1000000000000000000:ℚ) (14514269226753,14522420362957), powerIntervalFromScaled (338316589893049899/250000000000000000:ℚ) (15597880179600,15608333431333)⟩⟩,
    ⟨⟨powerIntervalFromScaled (128975936211/68526592000:ℚ) (38217040895470,38459492809668), powerIntervalFromScaled (194205511159/102789888000:ℚ) (38528282840674,38774192762805)⟩,⟨powerIntervalFromScaled (1744952386085292689/1000000000000000000:ℚ) (22661935510290,22689892588223), powerIntervalFromScaled (454618696708899899/250000000000000000:ℚ) (24078841404681,24110749989226)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8409137236893,8415980486319), powerIntervalFromScaled (119/128:ℚ) (8561656357754,8567900660919)⟩ ![
    ⟨⟨powerIntervalFromScaled (18335483231/10278988800:ℚ) (34107113851966,34305076377522), powerIntervalFromScaled (10823793191/6046464000:ℚ) (34363816404111,34564491350089)⟩,⟨powerIntervalFromScaled (1316827795565425289/1000000000000000000:ℚ) (14984625017637,14993760925133), powerIntervalFromScaled (1380469137941713283/1000000000000000000:ℚ) (16060791255362,16072263095299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73158023113/41115955200:ℚ) (33926053584152,34122108490171), powerIntervalFromScaled (734362748689/411159552000:ℚ) (34200191639324,34399136600857)⟩,⟨powerIntervalFromScaled (1298721768784025289/1000000000000000000:ℚ) (14682840234362,14691341694756), powerIntervalFromScaled (1363933663018513283/1000000000000000000:ℚ) (15778890539296,15789739648692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (194205511159/102789888000:ℚ) (38528282840674,38774192762805), powerIntervalFromScaled (22934955059/12092928000:ℚ) (38840858792045,39090253612476)⟩,⟨powerIntervalFromScaled (1758944694436225289/1000000000000000000:ℚ) (22929472036677,22958165221307), powerIntervalFromScaled (1833045364180413283/1000000000000000000:ℚ) (24362884823702,24395600963569)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8561656357754,8567900660919), powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734)⟩ ![
    ⟨⟨powerIntervalFromScaled (10823793191/6046464000:ℚ) (34363816404111,34564491350089), powerIntervalFromScaled (7693922341/4282912000:ℚ) (34621536047434,34824943356256)⟩,⟨powerIntervalFromScaled (662602080658713277/500000000000000000:ℚ) (15124901393733,15134335342779), powerIntervalFromScaled (694657454909019587/500000000000000000:ℚ) (16212249435174,16224058947288)⟩⟩,
    ⟨⟨powerIntervalFromScaled (734362748689/411159552000:ℚ) (34200191639324,34399136600857), powerIntervalFromScaled (92143158281/51394944000:ℚ) (34475495529036,34677353378199)⟩,⟨powerIntervalFromScaled (654420842419363277/500000000000000000:ℚ) (14851273618823,14860128036570), powerIntervalFromScaled (687277956006169587/500000000000000000:ℚ) (15959798039412,15971045915119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22934955059/12092928000:ℚ) (38840858792045,39090253612476), powerIntervalFromScaled (16307393737/8565824000:ℚ) (39154769359855,39407676033151)⟩,⟨powerIntervalFromScaled (886454200055413277/500000000000000000:ℚ) (23197459657204,23226894918948), powerIntervalFromScaled (923794088753769587/500000000000000000:ℚ) (24647445967347,24680976153155)⟩⟩]))

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB2T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB2T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734), powerIntervalFromScaled (121/128:ℚ) (8871061772782,8876052236118)⟩ ![
    ⟨⟨powerIntervalFromScaled (7693922341/4282912000:ℚ) (34621536047434,34824943356256), powerIntervalFromScaled (185303788121/102789888000:ℚ) (34880273212185,35086432871273)⟩,⟨powerIntervalFromScaled (666760035064304629/500000000000000000:ℚ) (15264577710050,15274310377992), powerIntervalFromScaled (1398100331530443939/1000000000000000000:ℚ) (16363123086302,16375271092238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (92143158281/51394944000:ℚ) (34475495529036,34677353378199), powerIntervalFromScaled (739927783807/411159552000:ℚ) (34751965782494,34956759406740)⟩,⟨powerIntervalFromScaled (659458009144404629/500000000000000000:ℚ) (15019556743066,15028766684369), powerIntervalFromScaled (1385132985077143939/1000000000000000000:ℚ) (16140589503731,16152238984245)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16307393737/8565824000:ℚ) (39154769359855,39407676033151), powerIntervalFromScaled (392860663373/205579776000:ℚ) (39470015152338,39726460697069)⟩,⟨powerIntervalFromScaled (893421700685354629/500000000000000000:ℚ) (23465886121326,23496069365522), powerIntervalFromScaled (1862103114110043939/1000000000000000000:ℚ) (24932512145272,24966862800356)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8871061772782,8876052236118), powerIntervalFromScaled (61/64:ℚ) (9027951223397,9032286512877)⟩ ![
    ⟨⟨powerIntervalFromScaled (185303788121/102789888000:ℚ) (34880273212185,35086432871273), powerIntervalFromScaled (92976720029/51394944000:ℚ) (35140028327282,35348960368938)⟩,⟨powerIntervalFromScaled (1341775403447873587/1000000000000000000:ℚ) (15403641658262,15413673653075), powerIntervalFromScaled (703412635919473321/500000000000000000:ℚ) (16513399249997,16525886497995)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739927783807/411159552000:ℚ) (34751965782494,34956759406740), powerIntervalFromScaled (371355150683/205579776000:ℚ) (35029602927146,35237355269107)⟩,⟨powerIntervalFromScaled (1328944660478773587/1000000000000000000:ℚ) (15187677094902,15197245059318), powerIntervalFromScaled (697832380927923321/500000000000000000:ℚ) (16321251881061,16333305735034)⟩⟩,
    ⟨⟨powerIntervalFromScaled (392860663373/205579776000:ℚ) (39470015152338,39726460697069), powerIntervalFromScaled (197171938529/102789888000:ℚ) (39786596775701,40046608274255)⟩,⟨powerIntervalFromScaled (1800749597463173587/1000000000000000000:ℚ) (23734739282143,23765676349240), powerIntervalFromScaled (938295031185323321/500000000000000000:ℚ) (25218070770945,25253248251531)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9027951223397,9032286512877), powerIntervalFromScaled (123/128:ℚ) (9186300588151,9189961682435)⟩ ![
    ⟨⟨powerIntervalFromScaled (92976720029/51394944000:ℚ) (35140028327282,35348960368938), powerIntervalFromScaled (12440206133/6852659200:ℚ) (35400801820326,35612526321609)⟩,⟨powerIntervalFromScaled (269994008752337497/200000000000000000:ℚ) (15542081061055,15552412921843), powerIntervalFromScaled (1415489600649643707/1000000000000000000:ℚ) (16663065099233,16675892264619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371355150683/205579776000:ℚ) (35029602927146,35237355269107), powerIntervalFromScaled (29819712757/16446382080:ℚ) (35308407488699,35519141546025)⟩,⟨powerIntervalFromScaled (267785500749617497/200000000000000000:ℚ) (15355622284947,15365550705721), powerIntervalFromScaled (1406151123091243707/1000000000000000000:ℚ) (16501772243202,16514233169757)⟩⟩,
    ⟨⟨powerIntervalFromScaled (197171938529/102789888000:ℚ) (39786596775701,40046608274255), powerIntervalFromScaled (131942363581/68526592000:ℚ) (40104514834141,40368119432539)⟩,⟨powerIntervalFromScaled (362925377720717497/200000000000000000:ℚ) (24004007094597,24035703760350), powerIntervalFromScaled (1891048911742643707/1000000000000000000:ℚ) (25504109359871,25540119955255)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9186300588151,9189961682435), powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992)⟩ ![
    ⟨⟨powerIntervalFromScaled (12440206133/6852659200:ℚ) (35400801820326,35612526321609), powerIntervalFromScaled (46813185983/25697472000:ℚ) (35662594117601,35877131200207)⟩,⟨powerIntervalFromScaled (21220373040277643/15625000000000000:ℚ) (15679883870539,15690516068035), powerIntervalFromScaled (1424093188995499881/1000000000000000000:ℚ) (16812107937113,16825275622789)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29819712757/16446382080:ℚ) (35308407488699,35519141546025), powerIntervalFromScaled (187068834121/102789888000:ℚ) (35588379991129,35802118816327)⟩,⟨powerIntervalFromScaled (42152013794220911/31250000000000000:ℚ) (15523380044652,15533671289031), powerIntervalFromScaled (1416591950607499881/1000000000000000000:ℚ) (16682137782985,16695008412027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131942363581/68526592000:ℚ) (40104514834141,40368119432539), powerIntervalFromScaled (99327576107/51394944000:ℚ) (40423769929858,40690994837570)⟩,⟨powerIntervalFromScaled (57139849248727161/31250000000000000:ℚ) (24273677613750,24306139589410), powerIntervalFromScaled (1905479552731799881/1000000000000000000:ℚ) (25790615527883,25827465460605)⟩⟩]))

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB2T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992), powerIntervalFromScaled (63/64:ℚ) (9670123614204,9671646619714)⟩ ![
    ⟨⟨powerIntervalFromScaled (46813185983/25697472000:ℚ) (35662594117601,35877131200207), powerIntervalFromScaled (31425341301/17131648000:ℚ) (36189236823476,36409459611761)⟩,⟨powerIntervalFromScaled (673953747050785967/500000000000000000:ℚ) (15507199303716,15517455432883), powerIntervalFromScaled (729652161385725983/500000000000000000:ℚ) (17426479397583,17441071625551)⟩⟩,
    ⟨⟨powerIntervalFromScaled (187068834121/102789888000:ℚ) (35588379991129,35802118816327), powerIntervalFromScaled (376920185801/205579776000:ℚ) (36151830905949,36371648643053)⟩,⟨powerIntervalFromScaled (670243040727185967/500000000000000000:ℚ) (15381896042186,15391881105352), powerIntervalFromScaled (727761612950325983/500000000000000000:ℚ) (17360168947272,17374605825336)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99327576107/51394944000:ℚ) (40423769929858,40690994837570), powerIntervalFromScaled (66712788633/34263296000:ℚ) (41066293632027,41340841039641)⟩,⟨powerIntervalFromScaled (912012537663635967/500000000000000000:ℚ) (24186914968813,24219130220462), powerIntervalFromScaled (976221232779725983/500000000000000000:ℚ) (26730061392982,26769696959138)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9670123614204,9671646619714), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (31425341301/17131648000:ℚ) (36189236823476,36409459611761), powerIntervalFromScaled (296642737/160609200:ℚ) (36719959829268,36945949342661)⟩,⟨powerIntervalFromScaled (681771841173687231/500000000000000000:ℚ) (15772261327720,15783095883923), powerIntervalFromScaled (369103691103982281/250000000000000000:ℚ) (17727558751434,17742861110822)⟩⟩,
    ⟨⟨powerIntervalFromScaled (376920185801/205579776000:ℚ) (36151830905949,36371648643053), powerIntervalFromScaled (296642737/160609200:ℚ) (36719959829268,36945949342661)⟩,⟨powerIntervalFromScaled (679901545297337231/500000000000000000:ℚ) (15708720911002,15719416189853), powerIntervalFromScaled (369103691103982281/250000000000000000:ℚ) (17727558751434,17742861110822)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66712788633/34263296000:ℚ) (41066293632027,41340841039641), powerIntervalFromScaled (3150337181/1606092000:ℚ) (41714172660409,41996152162590)⟩,⟨powerIntervalFromScaled (925624681601237231/500000000000000000:ℚ) (24719251042394,24752987428260), powerIntervalFromScaled (495358761602207281/250000000000000000:ℚ) (27315364194039,27356760641067)⟩⟩])

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB2T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB2T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB2T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB2T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB2T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB2T3Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB2T3Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB2T3Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB2T3Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB2T3Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB2T3Pack4Fast.wy smallRowParametersB2T3Pack4Fast.wz smallRowParametersB2T3Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((78/25:ℚ)):ℝ)≤p → p≤(((313/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(927505853/1070728000:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(3150337181/3212184000:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((5316032273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4358784273129/8000000000000:ℚ)):ℝ)*|v|^p+(((23669/125000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((78/25:ℚ)):ℝ)≤p → p≤(((313/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(649651937/803046000:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6214050273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3333514273129/8000000000000:ℚ)):ℝ)*|v|^p+(((200507/1000000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB2T2Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB2T3Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
