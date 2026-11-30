-- Prove2me | solution 1 for Hlawka310.small_row_band_3_packet_2_3_4
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-30T08:16:56.233005+00:00
-- url     : https://prove2.me/submissions/1da3430d-7f11-43c1-b1ca-11145b51e642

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

def smallRowParametersB3T2Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(313/100:ℚ), (157/50:ℚ)⟩ : RatInterval),⟨![(927505853/1070728000:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)],![(3150337181/3212184000:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(5311606273129/8000000000000:ℚ),(4354406273129/8000000000000:ℚ),(96753/500000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (96806782385,98927592614), powerIntervalFromScaled (559686231/4282912000:ℚ) (128433911523,131074332495)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (264148636523353021/500000000000000000:ℚ) (3915383594829,3920868524613)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (434129093374,440539807955)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (259202256892653021/500000000000000000:ℚ) (3808118484323,3813611300825)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (96806782385,98927592614), powerIntervalFromScaled (232871063/1606092000:ℚ) (160427393866,163555471516)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (264148636523353021/500000000000000000:ℚ) (3915383594829,3920868524613)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (559686231/4282912000:ℚ) (128433911523,131074332495), powerIntervalFromScaled (6508454567/25697472000:ℚ) (529269903269,536588454502)⟩,⟨powerIntervalFromScaled (92598067909670311/200000000000000000:ℚ) (3225250457905,3230703707489), powerIntervalFromScaled (43899689613889149/62500000000000000:ℚ) (5950506524546,5955119938992)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (434129093374,440539807955), powerIntervalFromScaled (296642737/856582400:ℚ) (1033842033748,1044863455735)⟩,⟨powerIntervalFromScaled (82432567885010311/200000000000000000:ℚ) (2718629189964,2723920676222), powerIntervalFromScaled (41989094727320399/62500000000000000:ℚ) (5573862572007,5578728546170)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/1606092000:ℚ) (160427393866,163555471516), powerIntervalFromScaled (882523/3212184:ℚ) (629942373929,638133532689)⟩,⟨powerIntervalFromScaled (90567166345930311/200000000000000000:ℚ) (3121839963611,3127270510961), powerIntervalFromScaled (43699730349245399/62500000000000000:ℚ) (5910720204884,5915362018785)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352)⟩ ![
    ⟨⟨powerIntervalFromScaled (6508454567/25697472000:ℚ) (529269903269,536588454502), powerIntervalFromScaled (1077816421/3426329600:ℚ) (841611202766,851401382813)⟩,⟨powerIntervalFromScaled (157038796644451073/250000000000000000:ℚ) (5049666554343,5054820192730), powerIntervalFromScaled (372784495147757383/500000000000000000:ℚ) (6495655309049,6499840707182)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (1033842033748,1044863455735), powerIntervalFromScaled (2076499159/5139494400:ℚ) (1437872293934,1450962545299)⟩,⟨powerIntervalFromScaled (142049767582301073/250000000000000000:ℚ) (4357551679272,4362959032739), powerIntervalFromScaled (347555888623807383/500000000000000000:ℚ) (5860057788826,5864735186873)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/3212184:ℚ) (629942373929,638133532689), powerIntervalFromScaled (1090913437/3212184000:ℚ) (991558486286,1002324710067)⟩,⟨powerIntervalFromScaled (153265713463101073/250000000000000000:ℚ) (4872390558258,4877623503945), powerIntervalFromScaled (367750871614757383/500000000000000000:ℚ) (6367177380161,6371470020361)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (1077816421/3426329600:ℚ) (841611202766,851401382813), powerIntervalFromScaled (2414697937/6424368000:ℚ) (1231882647928,1243996085812)⟩,⟨powerIntervalFromScaled (42012303021078707/62500000000000000:ℚ) (5578390338606,5583253497182), powerIntervalFromScaled (787678810658712221/1000000000000000000:ℚ) (7041850452418,7045538492454)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/5139494400:ℚ) (1437872293934,1450962545299), powerIntervalFromScaled (296642737/642436800:ℚ) (1913476275762,1928319747993)⟩,⟨powerIntervalFromScaled (37735280132447457/62500000000000000:ℚ) (4764183511409,4769460156207), powerIntervalFromScaled (728052701541912221/1000000000000000000:ℚ) (6272642345460,6277011429817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/3212184000:ℚ) (991558486286,1002324710067), powerIntervalFromScaled (649651937/1606092000:ℚ) (1441411830534,1454517594601)⟩,⟨powerIntervalFromScaled (40696543591147457/62500000000000000:ℚ) (5323560083650,5328573042659), powerIntervalFromScaled (772684082306712221/1000000000000000000:ℚ) (6845745172943,6849619321775)⟩⟩])))

private theorem firstLLChecked : firstLL.check smallRowParametersB3T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (15/32:ℚ) (1976124673794,1991154354867)⟩ ![
    ⟨⟨powerIntervalFromScaled (2414697937/6424368000:ℚ) (1231882647928,1243996085812), powerIntervalFromScaled (13928501391/34263296000:ℚ) (1456870814150,1470043853366)⟩,⟨powerIntervalFromScaled (28922238705437313/40000000000000000:ℚ) (6209483007446,6213901982158), powerIntervalFromScaled (390828065934062207/500000000000000000:ℚ) (6962871601138,6966635586695)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1913476275762,1928319747993), powerIntervalFromScaled (296642737/604646400:ℚ) (2178547386313,2194116525224)⟩,⟨powerIntervalFromScaled (26025948018005313/40000000000000000:ℚ) (5317602217129,5322618464007), powerIntervalFromScaled (356748384542362207/500000000000000000:ℚ) (6089224260183,6093735570961)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1441411830534,1454517594601), powerIntervalFromScaled (561399637/1284873600:ℚ) (1700125902938,1714261087437)⟩,⟨powerIntervalFromScaled (27945369769153313/40000000000000000:ℚ) (5903747056333,5908393806590), powerIntervalFromScaled (380351606803762207/500000000000000000:ℚ) (6690333439783,6694349137967)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1976124673794,1991154354867), powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066)⟩ ![
    ⟨⟨powerIntervalFromScaled (13928501391/34263296000:ℚ) (1456870814150,1470043853366), powerIntervalFromScaled (22467920677/51394944000:ℚ) (1702060203170,1716202350730)⟩,⟨powerIntervalFromScaled (731529279483003277/1000000000000000000:ℚ) (6316707017747,6321040732467), powerIntervalFromScaled (789745648207889741/1000000000000000000:ℚ) (7069019599874,7072681208073)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2178547386313,2194116525224), powerIntervalFromScaled (889928211/1713164800:ℚ) (2462008114770,2478186128513)⟩,⟨powerIntervalFromScaled (655330901704703277/1000000000000000000:ℚ) (5373929159234,5378913925386), powerIntervalFromScaled (717577990991589741/1000000000000000000:ℚ) (6140475817063,6144948205505)⟩⟩,
    ⟨⟨powerIntervalFromScaled (561399637/1284873600:ℚ) (1700125902938,1714261087437), powerIntervalFromScaled (1507694311/3212184000:ℚ) (1981698435752,1996744228306)⟩,⟨powerIntervalFromScaled (703475091725403277/1000000000000000000:ℚ) (5963957103176,5968560826710), powerIntervalFromScaled (765420139329089741/1000000000000000000:ℚ) (6751383666504,6755344395340)⟩⟩])

private theorem firstLRLLLChecked : firstLRLLL.check smallRowParametersB3T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def firstLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066), powerIntervalFromScaled (27/64:ℚ) (1577223760431,1590894839445)⟩ ![
    ⟨⟨powerIntervalFromScaled (22467920677/51394944000:ℚ) (1702060203170,1716202350730), powerIntervalFromScaled (31007339963/68526592000:ℚ) (1832295465970,1846883295141)⟩,⟨powerIntervalFromScaled (374574231451140123/500000000000000000:ℚ) (6541533646258,6545679826779), powerIntervalFromScaled (779622033442956561/1000000000000000000:ℚ) (6936261664179,6940050937486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2462008114770,2478186128513), powerIntervalFromScaled (10975781269/20557977600:ℚ) (2610681056614,2627116108341)⟩,⟨powerIntervalFromScaled (335562590791140123/500000000000000000:ℚ) (5565326394530,5570197661977), powerIntervalFromScaled (703627242282956561/1000000000000000000:ℚ) (5965852700629,5970455054777)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1507694311/3212184000:ℚ) (1981698435752,1996744228306), powerIntervalFromScaled (6239167681/12848736000:ℚ) (2131129196234,2146580186496)⟩,⟨powerIntervalFromScaled (359589386883390123/500000000000000000:ℚ) (6160615717899,6165072636401), powerIntervalFromScaled (751658210184756561/1000000000000000000:ℚ) (6573762704378,6577881047717)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1577223760431,1590894839445), powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626)⟩ ![
    ⟨⟨powerIntervalFromScaled (31007339963/68526592000:ℚ) (1832295465970,1846883295141), powerIntervalFromScaled (9617235707/20557977600:ℚ) (1967657591381,1982662656522)⟩,⟨powerIntervalFromScaled (150004022839685359/200000000000000000:ℚ) (6552721268104,6556857812328), powerIntervalFromScaled (780398624124935819/1000000000000000000:ℚ) (6946417128716,6950196769095)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/20557977600:ℚ) (2610681056614,2627116108341), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2764006278094,2780664906448)⟩,⟨powerIntervalFromScaled (134043977841165359/200000000000000000:ℚ) (5554298232714,5559176309799), powerIntervalFromScaled (702560065060535819/1000000000000000000:ℚ) (5952561124846,5957173061921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6239167681/12848736000:ℚ) (2131129196234,2146580186496), powerIntervalFromScaled (3223779059/6424368000:ℚ) (2286359927380,2302179864377)⟩,⟨powerIntervalFromScaled (143613678682585359/200000000000000000:ℚ) (6146643469801,6151111131175), powerIntervalFromScaled (750515251098535819/1000000000000000000:ℚ) (6559079056957,6563210112291)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626), powerIntervalFromScaled (25/64:ℚ) (1337723862777,1350357851364)⟩ ![
    ⟨⟨powerIntervalFromScaled (9617235707/20557977600:ℚ) (1967657591381,1982662656522), powerIntervalFromScaled (99322694251/205579776000:ℚ) (2108170544591,2123562561144)⟩,⟨powerIntervalFromScaled (374893695784612803/500000000000000000:ℚ) (6549733681542,6553872801871), powerIntervalFromScaled (780070458580400487/1000000000000000000:ℚ) (6942125133753,6945908847991)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2764006278094,2780664906448), powerIntervalFromScaled (3856355581/6852659200:ℚ) (2922001182993,2938848565132)⟩,⟨powerIntervalFromScaled (334129395585212803/500000000000000000:ℚ) (5530432357659,5535325059439), powerIntervalFromScaled (700435589909100487/1000000000000000000:ℚ) (5926129233477,5930760095678)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3223779059/6424368000:ℚ) (2286359927380,2302179864377), powerIntervalFromScaled (1331189711/2569747200:ℚ) (2447417372657,2463567935942)⟩,⟨powerIntervalFromScaled (357893427044712803/500000000000000000:ℚ) (6117966009855,6122455571987), powerIntervalFromScaled (748200224980500487/1000000000000000000:ℚ) (6529369975610,6533526600746)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1337723862777,1350357851364), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (99322694251/205579776000:ℚ) (2108170544591,2123562561144), powerIntervalFromScaled (4269709643/8565824000:ℚ) (2253857624693,2269604513244)⟩,⟨powerIntervalFromScaled (187112761033783271/250000000000000000:ℚ) (6532586694056,6536740560368), powerIntervalFromScaled (778638383091927763/1000000000000000000:ℚ) (6923405299752,6927206736102)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/6852659200:ℚ) (2922001182993,2938848565132), powerIntervalFromScaled (296642737/513949440:ℚ) (3084682785497,3101682763445)⟩,⟨powerIntervalFromScaled (166310804778758271/250000000000000000:ℚ) (5493798032821,5498712884427), powerIntervalFromScaled (697255319251727763/1000000000000000000:ℚ) (5886631858996,5891290673139)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1331189711/2569747200:ℚ) (2447417372657,2463567935942), powerIntervalFromScaled (429021187/803046000:ℚ) (2614327541993,2630768390649)⟩,⟨powerIntervalFromScaled (178083664098658271/250000000000000000:ℚ) (6074655694066,6079177951526), powerIntervalFromScaled (744713700285327763/1000000000000000000:ℚ) (6484708279796,6488902964345)⟩⟩]))

private theorem firstLRLLRChecked : firstLRLLR.check smallRowParametersB3T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split firstLRLLL firstLRLLR

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB3T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split firstLRLLLChecked firstLRLLRChecked

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076)⟩ ![
    ⟨⟨powerIntervalFromScaled (4269709643/8565824000:ℚ) (2253857624693,2269604513244), powerIntervalFromScaled (3199226641/6046464000:ℚ) (2560844260892,2577197682009)⟩,⟨powerIntervalFromScaled (365186576634228549/500000000000000000:ℚ) (6302042499217,6306388035854), powerIntervalFromScaled (1575110362818099/2000000000000000:ℚ) (7040226371735,7043915986831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3084682785497,3101682763445), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3424172301094,3441363781092)⟩,⟨powerIntervalFromScaled (321978271680078549/500000000000000000:ℚ) (5237425477539,5242484996781), powerIntervalFromScaled (1408945330657299/2000000000000000:ℚ) (5976389073835,5980983800099)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/803046000:ℚ) (2614327541993,2630768390649), powerIntervalFromScaled (3640559933/6424368000:ℚ) (2965806674335,2982699218645)⟩,⟨powerIntervalFromScaled (344911499802428549/500000000000000000:ℚ) (5794655961119,5799378328853), powerIntervalFromScaled (1503016379358099/2000000000000000:ℚ) (6571834786066,6575954801244)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076), powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163)⟩ ![
    ⟨⟨powerIntervalFromScaled (3199226641/6046464000:ℚ) (2560844260892,2577197682009), powerIntervalFromScaled (28768595039/51394944000:ℚ) (2888791963918,2905603063505)⟩,⟨powerIntervalFromScaled (180287183702692389/250000000000000000:ℚ) (6185429253935,6189866977546), powerIntervalFromScaled (778028647666839759/1000000000000000000:ℚ) (6915439850801,6919248805177)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3424172301094,3441363781092), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3782603813548,3799826752002)⟩,⟨powerIntervalFromScaled (157931591490267389/250000000000000000:ℚ) (5091909167100,5097042524958), powerIntervalFromScaled (691695843646639759/1000000000000000000:ℚ) (5817789011064,5822495597966)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3640559933/6424368000:ℚ) (2965806674335,2982699218645), powerIntervalFromScaled (384895037/642436800:ℚ) (3340992248687,3358151994787)⟩,⟨powerIntervalFromScaled (168973460420642389/250000000000000000:ℚ) (5623532840116,5628367627742), powerIntervalFromScaled (737532406322539759/1000000000000000000:ℚ) (6393026579267,6397297951101)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (28768595039/51394944000:ℚ) (2888791963918,2905603063505), powerIntervalFromScaled (1595946611/2569747200:ℚ) (3608226806647,3625455252051)⟩,⟨powerIntervalFromScaled (670472753056910653/1000000000000000000:ℚ) (5557377885991,5562254064746), powerIntervalFromScaled (780763593966934721/1000000000000000000:ℚ) (6951191473169,6954966577206)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3782603813548,3799826752002), powerIntervalFromScaled (296642737/428291200:ℚ) (4556783303987,4573549993148)⟩,⟨powerIntervalFromScaled (575663278947210653/1000000000000000000:ℚ) (4441928784674,4447313505373), powerIntervalFromScaled (691382409003934721/1000000000000000000:ℚ) (5813915468537,5818624707461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (384895037/642436800:ℚ) (3340992248687,3358151994787), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4163216446857,4180299130422)⟩,⟨powerIntervalFromScaled (614988365219810653/1000000000000000000:ℚ) (4894894977602,4900118381794), powerIntervalFromScaled (735543565490034721/1000000000000000000:ℚ) (6367709416475,6372001620499)⟩⟩])

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB3T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB3T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1595946611/2569747200:ℚ) (3608226806647,3625455252051), powerIntervalFromScaled (927505853/1070728000:ℚ) (7354349213647,7364917274613)⟩,⟨powerIntervalFromScaled (83085188511823941/250000000000000000:ℚ) (1981412793624,1986207126951), powerIntervalFromScaled (383433659667762769/500000000000000000:ℚ) (6770149715070,6774093381234)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4556783303987,4573549993148), powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978)⟩,⟨powerIntervalFromScaled (56193304952698941/250000000000000000:ℚ) (1115319493766,1118977791531), powerIntervalFromScaled (336005834800762769/500000000000000000:ℚ) (5576132254104,5580996817553)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4163216446857,4180299130422), powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978)⟩,⟨powerIntervalFromScaled (56193304952698941/250000000000000000:ℚ) (1115319493766,1118977791531), powerIntervalFromScaled (355684177657262769/500000000000000000:ℚ) (6062550369353,6067081682998)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB3T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB3T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB3T2Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7354349213647,7364917274613), powerIntervalFromScaled (14280407417/12848736000:ℚ) (12523473731058,12536710901065)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (112778149281676059/250000000000000000:ℚ) (3104398191604,3109824410288)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978), powerIntervalFromScaled (296642737/256974720:ℚ) (13576607645378,13596110968789)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85789949885651059/250000000000000000:ℚ) (2076919196861,2081798306942)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14303803284830,14327860622964)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85789949885651059/250000000000000000:ℚ) (2076919196861,2081798306942)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (14280407417/12848736000:ℚ) (12523473731058,12536710901065), powerIntervalFromScaled (2114076801/1713164800:ℚ) (15650025386067,15682968224841)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (382559612842834721/1000000000000000000:ℚ) (2436594237667,2441736007763)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13576607645378,13596110968789), powerIntervalFromScaled (3263070107/2569747200:ℚ) (16632505922384,16672281973939)⟩,⟨powerIntervalFromScaled (45186843003578549/500000000000000000:ℚ) (292361961666,293907827698), powerIntervalFromScaled (481490987752634721/1000000000000000000:ℚ) (3416398486136,3421880778284)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14303803284830,14327860622964), powerIntervalFromScaled (527096249/401523000:ℚ) (17853457372362,17902106067087)⟩,⟨powerIntervalFromScaled (81546624976178549/500000000000000000:ℚ) (696125630195,698900611005), powerIntervalFromScaled (604473397067434721/1000000000000000000:ℚ) (4772405927485,4777679379407)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (2114076801/1713164800:ℚ) (15650025386067,15682968224841), powerIntervalFromScaled (8715372299/6424368000:ℚ) (19148302803513,19206792386901)⟩,⟨powerIntervalFromScaled (7187315663169313/40000000000000000:ℚ) (802619832076,805648097470), powerIntervalFromScaled (654754676241127763/1000000000000000000:ℚ) (5366986932307,5371975626204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2569747200:ℚ) (16632505922384,16672281973939), powerIntervalFromScaled (296642737/214145600:ℚ) (20019227799602,20084571338426)⟩,⟨powerIntervalFromScaled (11117237808437313/40000000000000000:ℚ) (1523612118237,1527897908416), powerIntervalFromScaled (742532571393627763/1000000000000000000:ℚ) (6456818292068,6461036511134)⟩⟩,
    ⟨⟨powerIntervalFromScaled (527096249/401523000:ℚ) (17853457372362,17902106067087), powerIntervalFromScaled (2316775433/1606092000:ℚ) (21822866631437,21902966237919)⟩,⟨powerIntervalFromScaled (16001043608349313/40000000000000000:ℚ) (2601808457025,2607043507523), powerIntervalFromScaled (924372061342927763/1000000000000000000:ℚ) (8908661336391,8910198441237)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB3T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352)⟩ ![
    ⟨⟨powerIntervalFromScaled (8715372299/6424368000:ℚ) (19148302803513,19206792386901), powerIntervalFromScaled (24291105191/17131648000:ℚ) (21038294084554,21111884581777)⟩,⟨powerIntervalFromScaled (28502921079359957/62500000000000000:ℚ) (3154422394593,3159860638990), powerIntervalFromScaled (727648389113012221/1000000000000000000:ℚ) (6267524196635,6271897359334)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20019227799602,20084571338426), powerIntervalFromScaled (296642737/205579776:ℚ) (21837835744594,21918060854141)⟩,⟨powerIntervalFromScaled (33946202304916207/62500000000000000:ℚ) (4078085545096,4083550176507), powerIntervalFromScaled (808266016349412221/1000000000000000000:ℚ) (7313960173304,7317376527875)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (21822866631437,21902966237919), powerIntervalFromScaled (4841941303/3212184000:ℚ) (23966614777842,24065167368415)⟩,⟨powerIntervalFromScaled (45218945003884957/62500000000000000:ℚ) (6215126746021,6219541301520), powerIntervalFromScaled (1022976667776812221/1000000000000000000:ℚ) (10338936829329,10339452103261)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (24291105191/17131648000:ℚ) (21038294084554,21111884581777), powerIntervalFromScaled (38011826377/25697472000:ℚ) (23022917347380,23113229826730)⟩,⟨powerIntervalFromScaled (140436183328626073/250000000000000000:ℚ) (4285008520093,4290433384176), powerIntervalFromScaled (427219481647707383/500000000000000000:ℚ) (7936086949072,7938826282462)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (21837835744594,21918060854141), powerIntervalFromScaled (3856355581/2569747200:ℚ) (23740540799985,23837103078054)⟩,⟨powerIntervalFromScaled (160424724829626073/250000000000000000:ℚ) (5210465240031,5215538899966), powerIntervalFromScaled (463413144213907383/500000000000000000:ℚ) (8943440215260,8944931288103)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4841941303/3212184000:ℚ) (23966614777842,24065167368415), powerIntervalFromScaled (252516587/160609200:ℚ) (26217212717911,26336115168938)⟩,⟨powerIntervalFromScaled (213644200660826073/250000000000000000:ℚ) (7937968343106,7940705515797), powerIntervalFromScaled (588363748758107383/500000000000000000:ℚ) (12697026456992,12701560370442)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB3T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561)⟩ ![
    ⟨⟨powerIntervalFromScaled (38011826377/25697472000:ℚ) (23022917347380,23113229826730), powerIntervalFromScaled (15834797987/10278988800:ℚ) (25102694814705,25211400268885)⟩,⟨powerIntervalFromScaled (666932803844805591/1000000000000000000:ℚ) (5514314173806,5519216665703), powerIntervalFromScaled (61312403241439149/62500000000000000:ℚ) (9722025057741,9722434243647)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (23740540799985,23837103078054), powerIntervalFromScaled (2669784633/1713164800:ℚ) (25727772942302,25842169167829)⟩,⟨powerIntervalFromScaled (738695149105305591/1000000000000000000:ℚ) (6407842697580,6412101808584), powerIntervalFromScaled (65254708859839149/62500000000000000:ℚ) (10653321531877,10654329642782)⟩⟩,
    ⟨⟨powerIntervalFromScaled (252516587/160609200:ℚ) (26217212717911,26336115168938), powerIntervalFromScaled (5258722177/3212184000:ℚ) (28575247528933,28716453234347)⟩,⟨powerIntervalFromScaled (986362340897905591/1000000000000000000:ℚ) (9800239952105,9800535187250), powerIntervalFromScaled (83218984275576649/62500000000000000:ℚ) (15221109684698,15230673347417)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561), powerIntervalFromScaled (23/32:ℚ) (4932608142184,4948924597562)⟩ ![
    ⟨⟨powerIntervalFromScaled (15834797987/10278988800:ℚ) (25102694814705,25211400268885), powerIntervalFromScaled (9499901003/6046464000:ℚ) (26178424470487,26296968211558)⟩,⟨powerIntervalFromScaled (412247101764015411/500000000000000000:ℚ) (7530764476576,7533953528267), powerIntervalFromScaled (996236533225108923/1000000000000000000:ℚ) (9944745364222,9944827628009)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (25727772942302,25842169167829), powerIntervalFromScaled (3263070107/2055797760:ℚ) (26753217139457,26877104174942)⟩,⟨powerIntervalFromScaled (443501008143865411/500000000000000000:ℚ) (8384478699577,8386684610941), powerIntervalFromScaled (1054250129563508923/1000000000000000000:ℚ) (10806000938923,10807253431723)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5258722177/3212184000:ℚ) (28575247528933,28716453234347), powerIntervalFromScaled (10725834791/6424368000:ℚ) (29794731514434,29947838552901)⟩,⟨powerIntervalFromScaled (585874737475415411/500000000000000000:ℚ) (12618291234064,12622679634183), powerIntervalFromScaled (1361323567359408923/1000000000000000000:ℚ) (15723894851276,15734538951490)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4932608142184,4948924597562), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (9499901003/6046464000:ℚ) (26178424470487,26296968211558), powerIntervalFromScaled (6860360593/4282912000:ℚ) (27278130200269,27406948005969)⟩,⟨powerIntervalFromScaled (175822326409450311/200000000000000000:ℚ) (8275106968450,8277446364572), powerIntervalFromScaled (132094939126369063/125000000000000000:ℚ) (10843762122520,10845075556759)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (26753217139457,26877104174942), powerIntervalFromScaled (2076499159/1284873600:ℚ) (27799947987089,27933714939360)⟩,⟨powerIntervalFromScaled (187318179788850311/200000000000000000:ℚ) (9082242519722,9083547878530), powerIntervalFromScaled (138679525793756563/125000000000000000:ℚ) (11646037719567,11648691402341)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10725834791/6424368000:ℚ) (29794731514434,29947838552901), powerIntervalFromScaled (2733556307/1606092000:ℚ) (31041285567653,31206802700779)⟩,⟨powerIntervalFromScaled (248148467288390311/200000000000000000:ℚ) (13723283988239,13729779859878), powerIntervalFromScaled (179593122811494063/125000000000000000:ℚ) (17018512577022,17032047794559)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB3T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB3T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776)⟩ ![
    ⟨⟨powerIntervalFromScaled (6860360593/4282912000:ℚ) (27278130200269,27406948005969), powerIntervalFromScaled (167798991413/102789888000:ℚ) (28401872298542,28541405771177)⟩,⟨powerIntervalFromScaled (116696673325434407/125000000000000000:ℚ) (9039276197113,9040639384048), powerIntervalFromScaled (558582545451503021/500000000000000000:ℚ) (11765275532676,11768135617780)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (27799947987089,27933714939360), powerIntervalFromScaled (5636212003/3426329600:ℚ) (28868015407967,29012056211726)⟩,⟨powerIntervalFromScaled (123219395660684407/125000000000000000:ℚ) (9791376222211,9791684417758), powerIntervalFromScaled (582115067478953021/500000000000000000:ℚ) (12499657285383,12503827825200)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2733556307/1606092000:ℚ) (31041285567653,31206802700779), powerIntervalFromScaled (2228523133/1284873600:ℚ) (32314977493459,32493420078093)⟩,⟨powerIntervalFromScaled (163736115417734407/125000000000000000:ℚ) (14859935766566,14868738613921), powerIntervalFromScaled (756183260797303021/500000000000000000:ℚ) (18348854207440,18365514116386)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776), powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576)⟩ ![
    ⟨⟨powerIntervalFromScaled (167798991413/102789888000:ℚ) (28401872298542,28541405771177), powerIntervalFromScaled (85474664297/51394944000:ℚ) (29549710064223,29700406546942)⟩,⟨powerIntervalFromScaled (3858874638393051/3906250000000000:ℚ) (9822288153767,9822551098577), powerIntervalFromScaled (11774444369125551/10000000000000000:ℚ) (12708378819599,12712933774184)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (28868015407967,29012056211726), powerIntervalFromScaled (8602639373/5139494400:ℚ) (29957468555135,30112181908146)⟩,⟨powerIntervalFromScaled (32327694324097533/31250000000000000:ℚ) (10510065305044,10510847095941), powerIntervalFromScaled (12186219730329551/10000000000000000:ℚ) (13365792290823,13371591217853)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2228523133/1284873600:ℚ) (32314977493459,32493420078093), powerIntervalFromScaled (5675503051/3212184000:ℚ) (33615873981502,33807763875212)⟩,⟨powerIntervalFromScaled (43099450841260033/31250000000000000:ℚ) (16027489715633,16038797927852), powerIntervalFromScaled (15881801697395551/10000000000000000:ℚ) (19714154954078,19734172014760)⟩⟩])

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB3T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576), powerIntervalFromScaled (53/64:ℚ) (6679211820244,6691820109276)⟩ ![
    ⟨⟨powerIntervalFromScaled (85474664297/51394944000:ℚ) (29549710064223,29700406546942), powerIntervalFromScaled (345048994369/205579776000:ℚ) (30132683089598,30289130602830)⟩,⟨powerIntervalFromScaled (268162786129838689/250000000000000000:ℚ) (11083870541994,11085576057558), powerIntervalFromScaled (1178100784276188921/1000000000000000000:ℚ) (12718774571437,12723348807443)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (29957468555135,30112181908146), powerIntervalFromScaled (11569066743/6852659200:ℚ) (30510229932126,30670430542647)⟩,⟨powerIntervalFromScaled (278356748402638689/250000000000000000:ℚ) (11707557521240,11710317468502), powerIntervalFromScaled (1216230778257888921/1000000000000000000:ℚ) (13327328037273,13333052823492)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5675503051/3212184000:ℚ) (33615873981502,33807763875212), powerIntervalFromScaled (22910402641/12848736000:ℚ) (34276544481500,34475355732721)⟩,⟨powerIntervalFromScaled (369816884061813689/250000000000000000:ℚ) (17762652252586,17777916835524), powerIntervalFromScaled (1596723297265288921/1000000000000000000:ℚ) (19869950891498,19890360240262)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6679211820244,6691820109276), powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688)⟩ ![
    ⟨⟨powerIntervalFromScaled (345048994369/205579776000:ℚ) (30132683089598,30289130602830), powerIntervalFromScaled (2321328877/1370531840:ℚ) (30721701835336,30884014331119)⟩,⟨powerIntervalFromScaled (68768581431803933/62500000000000000:ℚ) (11505546905490,11507959744544), powerIntervalFromScaled (301875848838701091/250000000000000000:ℚ) (13187241199870,13192697374563)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (30510229932126,30670430542647), powerIntervalFromScaled (17501921483/10278988800:ℚ) (31068355836975,31234145137226)⟩,⟨powerIntervalFromScaled (71128249197603933/62500000000000000:ℚ) (12089436934953,12092867244745), powerIntervalFromScaled (310629118991376091/250000000000000000:ℚ) (13752086152778,13758638787610)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22910402641/12848736000:ℚ) (34276544481500,34475355732721), powerIntervalFromScaled (11559396539/6424368000:ℚ) (34944040644909,35149906114517)⟩,⟨powerIntervalFromScaled (94667715131191433/62500000000000000:ℚ) (18390114688198,18406873876696), powerIntervalFromScaled (408523143423651091/250000000000000000:ℚ) (20556001714013,20578160106461)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688), powerIntervalFromScaled (55/64:ℚ) (7230211660126,7241177345678)⟩ ![
    ⟨⟨powerIntervalFromScaled (2321328877/1370531840:ℚ) (30721701835336,30884014331119), powerIntervalFromScaled (351349668731/205579776000:ℚ) (31316773448939,31485065574558)⟩,⟨powerIntervalFromScaled (563949927719418809/500000000000000000:ℚ) (11931526974971,11934677860843), powerIntervalFromScaled (1236868603528567079/1000000000000000000:ℚ) (13660462979820,13666835358495)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (31068355836975,31234145137226), powerIntervalFromScaled (2076499159/1209292800:ℚ) (31631852208289,31803332208505)⟩,⟨powerIntervalFromScaled (581282627801368809/500000000000000000:ℚ) (12473438489336,12477561107756), powerIntervalFromScaled (1268695266923267079/1000000000000000000:ℚ) (14179311144747,14186716264107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11559396539/6424368000:ℚ) (34944040644909,35149906114517), powerIntervalFromScaled (4665436703/2569747200:ℚ) (35618370511178,35831423847396)⟩,⟨powerIntervalFromScaled (775066868198068809/500000000000000000:ℚ) (19025090150955,19043394508265), powerIntervalFromScaled (1671504430812367079/1000000000000000000:ℚ) (21250217930916,21274181124033)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7230211660126,7241177345678), powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105)⟩ ![
    ⟨⟨powerIntervalFromScaled (351349668731/205579776000:ℚ) (31316773448939,31485065574558), powerIntervalFromScaled (44312500739/25697472000:ℚ) (31917905021870,32092292115105)⟩,⟨powerIntervalFromScaled (231091593756509451/200000000000000000:ℚ) (12361709180670,12365628513441), powerIntervalFromScaled (633097736404875553/500000000000000000:ℚ) (14138336247019,14145658759640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (31631852208289,31803332208505), powerIntervalFromScaled (296642737/171316480:ℚ) (32200724941046,32377998225782)⟩,⟨powerIntervalFromScaled (237393168943509451/200000000000000000:ℚ) (12859451302698,12864287704767), powerIntervalFromScaled (647383041938725553/500000000000000000:ℚ) (14608888102241,14617169845880)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4665436703/2569747200:ℚ) (35618370511178,35831423847396), powerIntervalFromScaled (367743343/200761500:ℚ) (36299542056958,36519917689985)⟩,⟨powerIntervalFromScaled (317123535001289451/200000000000000000:ℚ) (19667500463220,19687400408132), powerIntervalFromScaled (854479015148875553/500000000000000000:ℚ) (21952520252858,21978343864923)⟩⟩]))

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB3T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB3T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105), powerIntervalFromScaled (57/64:ℚ) (7804535255767,7813580628348)⟩ ![
    ⟨⟨powerIntervalFromScaled (44312500739/25697472000:ℚ) (31917905021870,32092292115105), powerIntervalFromScaled (119216781031/68526592000:ℚ) (32525103590484,32705701674943)⟩,⟨powerIntervalFromScaled (295742707077206097/250000000000000000:ℚ) (12795994703197,12800712560219), powerIntervalFromScaled (1295483088321823051/1000000000000000000:ℚ) (14620759989201,14629066230769)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (32200724941046,32377998225782), powerIntervalFromScaled (35893771177/20557977600:ℚ) (32774979887285,32958149611770)⟩,⟨powerIntervalFromScaled (302813205056606097/250000000000000000:ℚ) (13247367005587,13252938197675), powerIntervalFromScaled (1320727882004523051/1000000000000000000:ℚ) (15040704576996,15049886590705)⟩⟩,
    ⟨⟨powerIntervalFromScaled (367743343/200761500:ℚ) (36299542056958,36519917689985), powerIntervalFromScaled (23743964389/12848736000:ℚ) (36987563197139,37215396333881)⟩,⟨powerIntervalFromScaled (405283632954406097/250000000000000000:ℚ) (20317269670903,20338815477808), powerIntervalFromScaled (1746452554215623051/1000000000000000000:ℚ) (22662831561891,22690571072301)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7804535255767,7813580628348), powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450)⟩ ![
    ⟨⟨powerIntervalFromScaled (119216781031/68526592000:ℚ) (32525103590484,32705701674943), powerIntervalFromScaled (180400340137/102789888000:ℚ) (33138376136944,33325301917457)⟩,⟨powerIntervalFromScaled (24208752747390879/20000000000000000:ℚ) (13234287317858,13239833454359), powerIntervalFromScaled (1324730555488111177/1000000000000000000:ℚ) (15107635701629,15116958932638)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (32774979887285,32958149611770), powerIntervalFromScaled (18095206957/10278988800:ℚ) (33354622856768,33543792743314)⟩,⟨powerIntervalFromScaled (24708505340992879/20000000000000000:ℚ) (13637079622493,13643406144802), powerIntervalFromScaled (1346579638073811177/1000000000000000000:ℚ) (15474650471287,15484755909156)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23743964389/12848736000:ℚ) (36987563197139,37215396333881), powerIntervalFromScaled (11976177413/6424368000:ℚ) (37682441785874,37917868404743)⟩,⟨powerIntervalFromScaled (33133671960700879/20000000000000000:ℚ) (20974323925638,20997565724634), powerIntervalFromScaled (1783987204216711177/1000000000000000000:ℚ) (23381076799673,23410787548826)⟩⟩])

private theorem firstRRRRLLChecked : firstRRRRLL.check smallRowParametersB3T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450), powerIntervalFromScaled (59/64:ℚ) (8402299551891,8409137236896)⟩ ![
    ⟨⟨powerIntervalFromScaled (180400340137/102789888000:ℚ) (33138376136944,33325301917457), powerIntervalFromScaled (72790203491/41115955200:ℚ) (33757729590107,33951100448197)⟩,⟨powerIntervalFromScaled (38683050519589843/31250000000000000:ℚ) (13676493251731,13682897101518), powerIntervalFromScaled (1353936999264633171/1000000000000000000:ℚ) (15598867254064,15609240401034)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (33354622856768,33543792743314), powerIntervalFromScaled (12162352217/6852659200:ℚ) (33939659617631,34134933952097)⟩,⟨powerIntervalFromScaled (39358821519039843/31250000000000000:ℚ) (14028485462250,14035587391351), powerIntervalFromScaled (1372320349654633171/1000000000000000000:ℚ) (15910617933786,15921669460522)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11976177413/6424368000:ℚ) (37682441785874,37917868404743), powerIntervalFromScaled (24160745263/12848736000:ℚ) (38384185617570,38627342463367)⟩,⟨powerIntervalFromScaled (52883255672496093/31250000000000000:ℚ) (21638591375715,21663579152769), powerIntervalFromScaled (1821561200781633171/1000000000000000000:ℚ) (24107182863739,24138920052964)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8402299551891,8409137236896), powerIntervalFromScaled (119/128:ℚ) (8555416605454,8561656357757)⟩ ![
    ⟨⟨powerIntervalFromScaled (72790203491/41115955200:ℚ) (33757729590107,33951100448197), powerIntervalFromScaled (731052372091/411159552000:ℚ) (34069688807609,34266326432802)⟩,⟨powerIntervalFromScaled (1282593533202800867/1000000000000000000:ℚ) (14407809109364,14415678126882), powerIntervalFromScaled (1351423725113003821/1000000000000000000:ℚ) (15556399246592,15566680700168)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (33939659617631,34134933952097), powerIntervalFromScaled (73270756039/41115955200:ℚ) (34234202461149,34432568301922)⟩,⟨powerIntervalFromScaled (1300786535955200867/1000000000000000000:ℚ) (14708667758640,14717155848685), powerIntervalFromScaled (1368047912025003821/1000000000000000000:ℚ) (15837989454347,15848882114665)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24160745263/12848736000:ℚ) (38384185617570,38627342463367), powerIntervalFromScaled (48529880963/25697472000:ℚ) (38737634419183,38984707895862)⟩,⟨powerIntervalFromScaled (1745239135949100867/1000000000000000000:ℚ) (22639731493421,22667408165976), powerIntervalFromScaled (1823261871419003821/1000000000000000000:ℚ) (24140214759065,24172044922148)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8555416605454,8561656357757), powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072)⟩ ![
    ⟨⟨powerIntervalFromScaled (731052372091/411159552000:ℚ) (34069688807609,34266326432802), powerIntervalFromScaled (30591779553/17131648000:ℚ) (34383170826394,34583104815814)⟩,⟨powerIntervalFromScaled (40513310161365801/31250000000000000:ℚ) (14636375796909,14644714284069), powerIntervalFromScaled (682917353200478937/500000000000000000:ℚ) (15800408124329,15811218775609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (34234202461149,34432568301922), powerIntervalFromScaled (9195924847/5139494400:ℚ) (34530095897025,34731579525321)⟩,⟨powerIntervalFromScaled (41027415328678301/31250000000000000:ℚ) (14909705307340,14918612220346), powerIntervalFromScaled (690341088675828937/500000000000000000:ℚ) (16053069034051,16064433596784)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48529880963/25697472000:ℚ) (38737634419183,38984707895862), powerIntervalFromScaled (243691357/128487360:ℚ) (39092802427857,39343827006734)⟩,⟨powerIntervalFromScaled (55100640197534551/31250000000000000:ℚ) (22982812606979,23011426159809), powerIntervalFromScaled (920953462746478937/500000000000000000:ℚ) (24503297956573,24536154525087)⟩⟩]))

private theorem firstRRRRLRChecked : firstRRRRLR.check smallRowParametersB3T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split firstRRRRLL firstRRRRLR

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB3T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRLLChecked firstRRRRLRChecked

private def firstRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072), powerIntervalFromScaled (121/128:ℚ) (8866074115283,8871061772785)⟩ ![
    ⟨⟨powerIntervalFromScaled (30591779553/17131648000:ℚ) (34383170826394,34583104815814), powerIntervalFromScaled (737353046453/411159552000:ℚ) (34698176497960,34901436532072)⟩,⟨powerIntervalFromScaled (262049263516841667/200000000000000000:ℚ) (14865885172088,14874700446230), powerIntervalFromScaled (1380234811726935229/1000000000000000000:ℚ) (16045437533183,16056785277538)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (34530095897025,34731579525321), powerIntervalFromScaled (24621347171/13705318400:ℚ) (34827340634850,35031968401353)⟩,⟨powerIntervalFromScaled (264987764929461667/200000000000000000:ℚ) (15111120885864,15120451482415), powerIntervalFromScaled (1393287998655035229/1000000000000000000:ℚ) (16268582959215,16280424708579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (243691357/128487360:ℚ) (39092802427857,39343827006734), powerIntervalFromScaled (48946661837/25697472000:ℚ) (39449690601518,39704700848304)⟩,⟨powerIntervalFromScaled (356241895546101667/200000000000000000:ℚ) (23327679405660,23357242453619), powerIntervalFromScaled (1860561243350135229/1000000000000000000:ℚ) (24868284391228,24902180876040)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8866074115283,8871061772785), powerIntervalFromScaled (61/64:ℚ) (9023618014760,9027951223400)⟩ ![
    ⟨⟨powerIntervalFromScaled (737353046453/411159552000:ℚ) (34698176497960,34901436532072), powerIntervalFromScaled (370251691817/205579776000:ℚ) (35014706670632,35221322512973)⟩,⟨powerIntervalFromScaled (6620273091422027/5000000000000000:ℚ) (15096326306102,15105625644285), powerIntervalFromScaled (1394623939390951373/1000000000000000000:ℚ) (16291476299528,16303368991231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (34827340634850,35031968401353), powerIntervalFromScaled (1483213685/822319104:ℚ) (35125937381730,35333735706383)⟩,⟨powerIntervalFromScaled (6684855159867027/5000000000000000:ℚ) (15312902257365,15322661340478), powerIntervalFromScaled (1405865258731951373/1000000000000000000:ℚ) (16484518585637,16496842746163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48946661837/25697472000:ℚ) (39449690601518,39704700848304), powerIntervalFromScaled (24577526137/12848736000:ℚ) (39808299894534,40067330469026)⟩,⟨powerIntervalFromScaled (8996030143201027/5000000000000000:ℚ) (23674323554077,23704848693888), powerIntervalFromScaled (1879224734996251373/1000000000000000000:ℚ) (25235165624359,25270115519134)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9023618014760,9027951223400), powerIntervalFromScaled (123/128:ℚ) (9182640952376,9186300588154)⟩ ![
    ⟨⟨powerIntervalFromScaled (370251691817/205579776000:ℚ) (35014706670632,35221322512973), powerIntervalFromScaled (49576914721/27410636800:ℚ) (35332762189589,35542763686499)⟩,⟨powerIntervalFromScaled (668925368018830787/500000000000000000:ℚ) (15327688394816,15337479033879), powerIntervalFromScaled (35225049718585739/25000000000000000:ℚ) (16538513372805,16550958825074)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (35125937381730,35333735706383), powerIntervalFromScaled (74457326987/41115955200:ℚ) (35425886842306,35636882214098)⟩,⟨powerIntervalFromScaled (674486903573730787/500000000000000000:ℚ) (15515037305650,15525229620945), powerIntervalFromScaled (35460346037583239/25000000000000000:ℚ) (16700863389136,16713675125826)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24577526137/12848736000:ℚ) (39808299894534,40067330469026), powerIntervalFromScaled (49363442711/25697472000:ℚ) (40168631257744,40431716913526)⟩,⟨powerIntervalFromScaled (908605029213930787/500000000000000000:ℚ) (24022736819718,24054236629994), powerIntervalFromScaled (47447432786153239/25000000000000000:ℚ) (25603933319239,25639950100446)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9182640952376,9186300588154), powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189)⟩ ![
    ⟨⟨powerIntervalFromScaled (49576914721/27410636800:ℚ) (35332762189589,35542763686499), powerIntervalFromScaled (186701014499/102789888000:ℚ) (35652343896885,35865760977242)⟩,⟨powerIntervalFromScaled (1351634580553913659/1000000000000000000:ℚ) (15559960755702,15570249892325), powerIntervalFromScaled (177921107520713857/125000000000000000:ℚ) (16786537822537,16799543807584)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (35425886842306,35636882214098), powerIntervalFromScaled (6229497477/3426329600:ℚ) (35727189718768,35941408695528)⟩,⟨powerIntervalFromScaled (1360947045825613659/1000000000000000000:ℚ) (15717514032736,15728144268602), powerIntervalFromScaled (178866703999288857/125000000000000000:ℚ) (16917604963142,16930909381623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49363442711/25697472000:ℚ) (40168631257744,40431716913526), powerIntervalFromScaled (12392958287/6424368000:ℚ) (40530685638487,40797861222625)⟩,⟨powerIntervalFromScaled (1835221487369413659/1000000000000000000:ℚ) (24372911070517,24405398111775), powerIntervalFromScaled (239572360588001357/125000000000000000:ℚ) (25974579238680,26011676365595)⟩⟩]))

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB3T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189), powerIntervalFromScaled (125/128:ℚ) (9505130695527,9507385249722)⟩ ![
    ⟨⟨powerIntervalFromScaled (186701014499/102789888000:ℚ) (35652343896885,35865760977242), powerIntervalFromScaled (749954395177/411159552000:ℚ) (35973452631478,36190315306433)⟩,⟨powerIntervalFromScaled (682703031231299891/500000000000000000:ℚ) (15793132824866,15803927615634), powerIntervalFromScaled (1437724455052204643/1000000000000000000:ℚ) (17035538835458,17049113084540)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (35727189718768,35941408695528), powerIntervalFromScaled (75050612461/41115955200:ℚ) (36029846710879,36247315919065)⟩,⟨powerIntervalFromScaled (686445322325449891/500000000000000000:ℚ) (15920320556462,15931393344232), powerIntervalFromScaled (1443424516315404643/1000000000000000000:ℚ) (17134731016379,17148533163061)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12392958287/6424368000:ℚ) (40530685638487,40797861222625), powerIntervalFromScaled (9956044717/5139494400:ℚ) (40894463980629,41165764433374)⟩,⟨powerIntervalFromScaled (926620118311399891/500000000000000000:ℚ) (24724838272496,24758325087184), powerIntervalFromScaled (1935269367746304643/1000000000000000000:ℚ) (26347095242747,26385286157457)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9505130695527,9507385249722), powerIntervalFromScaled (63/64:ℚ) (9668600848526,9670123614207)⟩ ![
    ⟨⟨powerIntervalFromScaled (749954395177/411159552000:ℚ) (35973452631478,36190315306433), powerIntervalFromScaled (7383379729/4030976000:ℚ) (36296089229253,36516427591963)⟩,⟨powerIntervalFromScaled (1379165093297290817/1000000000000000000:ℚ) (16027194154217,16038501715680), powerIntervalFromScaled (1452068675792415737/1000000000000000000:ℚ) (17285505712750,17299655916217)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (36029846710879,36247315919065), powerIntervalFromScaled (37673627599/20557977600:ℚ) (36333858515989,36554604650484)⟩,⟨powerIntervalFromScaled (1384804501237390817/1000000000000000000:ℚ) (16123445108214,16134965022329), powerIntervalFromScaled (1455886381644515737/1000000000000000000:ℚ) (17352229370625,17366534232857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9956044717/5139494400:ℚ) (40894463980629,41165764433374), powerIntervalFromScaled (24994307011/12848736000:ℚ) (41259967224591,41535427579081)⟩,⟨powerIntervalFromScaled (1871266228212390817/1000000000000000000:ℚ) (25078510487504,25113009600013), powerIntervalFromScaled (1953968674504215737/1000000000000000000:ℚ) (26721473286529,26760771413940)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9668600848526,9670123614207), powerIntervalFromScaled (127/128:ℚ) (9833556734942,9834328028497)⟩ ![
    ⟨⟨powerIntervalFromScaled (7383379729/4030976000:ℚ) (36296089229253,36516427591963), powerIntervalFromScaled (756255069539/411159552000:ℚ) (36620254523043,36844098748418)⟩,⟨powerIntervalFromScaled (1392911585479721807/1000000000000000000:ℚ) (16262134408713,16273961817452), powerIntervalFromScaled (733200712877185753/500000000000000000:ℚ) (17536427867386,17551161674735)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (36333858515989,36554604650484), powerIntervalFromScaled (296642737/161239040:ℚ) (36639225829055,36863275652963)⟩,⟨powerIntervalFromScaled (1396688514153321807/1000000000000000000:ℚ) (16326876030690,16338847588876), powerIntervalFromScaled (734159558104435753/500000000000000000:ℚ) (17570087958537,17584900464765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24994307011/12848736000:ℚ) (41259967224591,41535427579081), powerIntervalFromScaled (50197004459/25697472000:ℚ) (41627196307374,41906851689341)⟩,⟨powerIntervalFromScaled (1889299385013521807/1000000000000000000:ℚ) (25433919871010,25469443787701), powerIntervalFromScaled (986338359923335753/500000000000000000:ℚ) (27097705417987,27138124165833)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9833556734942,9834328028497), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (756255069539/411159552000:ℚ) (36620254523043,36844098748418), powerIntervalFromScaled (296642737/160609200:ℚ) (36945949342658,37173329687097)⟩,⟨powerIntervalFromScaled (703322726152037231/500000000000000000:ℚ) (16497943363703,16510297656395), powerIntervalFromScaled (740361304633512801/500000000000000000:ℚ) (17788294821539,17803619841465)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (36639225829055,36863275652963), powerIntervalFromScaled (296642737/160609200:ℚ) (36945949342658,37173329687097)⟩,⟨powerIntervalFromScaled (704271291452637231/500000000000000000:ℚ) (16530601775761,16543029439194), powerIntervalFromScaled (740361304633512801/500000000000000000:ℚ) (17788294821539,17803619841465)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50197004459/25697472000:ℚ) (41627196307374,41906851689341), powerIntervalFromScaled (3150337181/1606092000:ℚ) (41996152162587,42280037790062)⟩,⟨powerIntervalFromScaled (953669815368587231/500000000000000000:ℚ) (25791058669975,25827619879200), powerIntervalFromScaled (995696709781762801/500000000000000000:ℚ) (27475783775868,27517336534715)⟩⟩]))

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB3T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB3T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB3T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB3T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB3T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB3T2Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB3T2Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (96806782385,98927592614), powerIntervalFromScaled (4253796047/12848736000:ℚ) (938903138929,949339668528)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (254361917773403021/500000000000000000:ℚ) (3704079070920,3709575228546)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (434129093374,440539807955)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (259202256892653021/500000000000000000:ℚ) (3808118484323,3813611300825)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (96806782385,98927592614), powerIntervalFromScaled (739617643/2141456000:ℚ) (1027916763624,1038902921797)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (254361917773403021/500000000000000000:ℚ) (3704079070920,3709575228546)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (4253796047/12848736000:ℚ) (938903138929,949339668528), powerIntervalFromScaled (11290109653/25697472000:ℚ) (1720317483296,1734524846866)⟩,⟨powerIntervalFromScaled (68639340062390311/200000000000000000:ℚ) (2077247393638,2082126783554), powerIntervalFromScaled (38834256942601649/62500000000000000:ℚ) (4969459465674,4974650156356)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (434129093374,440539807955), powerIntervalFromScaled (296642737/856582400:ℚ) (1033842033748,1044863455735)⟩,⟨powerIntervalFromScaled (82432567885010311/200000000000000000:ℚ) (2718629189964,2723920676222), powerIntervalFromScaled (41989094727320399/62500000000000000:ℚ) (5573862572007,5578728546170)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/2141456000:ℚ) (1027916763624,1038902921797), powerIntervalFromScaled (5920919543/12848736000:ℚ) (1905248082231,1920066390355)⟩,⟨powerIntervalFromScaled (64928509192610311/200000000000000000:ℚ) (1914336659526,1919067358579), powerIntervalFromScaled (38277921788257899/62500000000000000:ℚ) (4865196826430,4870432789456)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352)⟩ ![
    ⟨⟨powerIntervalFromScaled (11290109653/25697472000:ℚ) (1720317483296,1734524846866), powerIntervalFromScaled (5072547373/10278988800:ℚ) (2206023010804,2221658389640)⟩,⟨powerIntervalFromScaled (122782371473776073/250000000000000000:ℚ) (3517366385989,3522857514461), powerIntervalFromScaled (313232116146407383/500000000000000000:ℚ) (5029703927016,5034866966179)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (1033842033748,1044863455735), powerIntervalFromScaled (2076499159/5139494400:ℚ) (1437872293934,1450962545299)⟩,⟨powerIntervalFromScaled (142049767582301073/250000000000000000:ℚ) (4357551679272,4362959032739), powerIntervalFromScaled (347555888623807383/500000000000000000:ℚ) (5860057788826,5864735186873)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5920919543/12848736000:ℚ) (1905248082231,1920066390355), powerIntervalFromScaled (4441684257/8565824000:ℚ) (2452596291655,2468756644854)⟩,⟨powerIntervalFromScaled (116604915093426073/250000000000000000:ℚ) (3260416042214,3265875875678), powerIntervalFromScaled (303985586199657383/500000000000000000:ℚ) (4813041440035,4818298802918)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (5072547373/10278988800:ℚ) (2206023010804,2221658389640), powerIntervalFromScaled (3518156803/6424368000:ℚ) (2756496420501,2773145043561)⟩,⟨powerIntervalFromScaled (32455122035147457/62500000000000000:ℚ) (3817593843967,3823086143578), powerIntervalFromScaled (651237629854912221/1000000000000000000:ℚ) (5324676615387,5329688957126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/5139494400:ℚ) (1437872293934,1450962545299), powerIntervalFromScaled (296642737/642436800:ℚ) (1913476275762,1928319747993)⟩,⟨powerIntervalFromScaled (37735280132447457/62500000000000000:ℚ) (4764183511409,4769460156207), powerIntervalFromScaled (728052701541912221/1000000000000000000:ℚ) (6272642345460,6277011429817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4441684257/8565824000:ℚ) (2452596291655,2468756644854), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3074068724043,3091059993156)⟩,⟨powerIntervalFromScaled (30468153600178707/62500000000000000:ℚ) (3479135467071,3484623765605), powerIntervalFromScaled (626580301769812221/1000000000000000000:ℚ) (5031073382092,5036235780124)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB3T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (15/32:ℚ) (1976124673794,1991154354867)⟩ ![
    ⟨⟨powerIntervalFromScaled (3518156803/6424368000:ℚ) (2756496420501,2773145043561), powerIntervalFromScaled (59073026407/102789888000:ℚ) (3056321892614,3073298217296)⟩,⟨powerIntervalFromScaled (22509221249717313/40000000000000000:ℚ) (4296063147997,4301485461312), powerIntervalFromScaled (314597377305412207/500000000000000000:ℚ) (5061951748861,5067099543353)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1913476275762,1928319747993), powerIntervalFromScaled (296642737/604646400:ℚ) (2178547386313,2194116525224)⟩,⟨powerIntervalFromScaled (26025948018005313/40000000000000000:ℚ) (5317602217129,5322618464007), powerIntervalFromScaled (356748384542362207/500000000000000000:ℚ) (6089224260183,6093735570961)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3074068724043,3091059993156), powerIntervalFromScaled (10366582199/17131648000:ℚ) (3412950659746,3430138414907)⟩,⟨powerIntervalFromScaled (21081860459273313/40000000000000000:ℚ) (3901769346195,3907255522567), powerIntervalFromScaled (298718762128312207/500000000000000000:ℚ) (4691000720752,4696304846068)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1976124673794,1991154354867), powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066)⟩ ![
    ⟨⟨powerIntervalFromScaled (59073026407/102789888000:ℚ) (3056321892614,3073298217296), powerIntervalFromScaled (30927771983/51394944000:ℚ) (3372690028028,3389862995848)⟩,⟨powerIntervalFromScaled (564163214971203277/1000000000000000000:ℚ) (4312145316130,4317563842830), powerIntervalFromScaled (629800540361489741/1000000000000000000:ℚ) (5069115076603,5074259443059)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2178547386313,2194116525224), powerIntervalFromScaled (889928211/1713164800:ℚ) (2462008114770,2478186128513)⟩,⟨powerIntervalFromScaled (655330901704703277/1000000000000000000:ℚ) (5373929159234,5378913925386), powerIntervalFromScaled (717577990991589741/1000000000000000000:ℚ) (6140475817063,6144948205505)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10366582199/17131648000:ℚ) (3412950659746,3430138414907), powerIntervalFromScaled (16291480141/25697472000:ℚ) (3770770523676,3787995043785)⟩,⟨powerIntervalFromScaled (524350010177503277/1000000000000000000:ℚ) (3872470154130,3877958772432), powerIntervalFromScaled (594137663648289741/1000000000000000000:ℚ) (4652975711806,4658293444717)⟩⟩])

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB3T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066), powerIntervalFromScaled (27/64:ℚ) (1577223760431,1590894839445)⟩ ![
    ⟨⟨powerIntervalFromScaled (30927771983/51394944000:ℚ) (3372690028028,3389862995848), powerIntervalFromScaled (7440800323/12092928000:ℚ) (3537111186796,3554330677385)⟩,⟨powerIntervalFromScaled (289201862338940123/500000000000000000:ℚ) (4473036896062,4478412666523), powerIntervalFromScaled (612559050957156561/1000000000000000000:ℚ) (4866507831385,4871743245706)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2462008114770,2478186128513), powerIntervalFromScaled (10975781269/20557977600:ℚ) (2610681056614,2627116108341)⟩,⟨powerIntervalFromScaled (335562590791140123/500000000000000000:ℚ) (5565326394530,5570197661977), powerIntervalFromScaled (703627242282956561/1000000000000000000:ℚ) (5965852700629,5970455054777)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16291480141/25697472000:ℚ) (3770770523676,3787995043785), powerIntervalFromScaled (22216378083/34263296000:ℚ) (3956821109034,3974001024382)⟩,⟨powerIntervalFromScaled (268218344989090123/500000000000000000:ℚ) (4004348268825,4009823323919), powerIntervalFromScaled (572751001392356561/1000000000000000000:ℚ) (4408946248869,4414340103915)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1577223760431,1590894839445), powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626)⟩ ![
    ⟨⟨powerIntervalFromScaled (7440800323/12092928000:ℚ) (3537111186796,3554330677385), powerIntervalFromScaled (2585522461/4111595520:ℚ) (3705707801567,3722937903656)⟩,⟨powerIntervalFromScaled (115198517897005359/200000000000000000:ℚ) (4445663278416,4451046941779), powerIntervalFromScaled (609917052042335819/1000000000000000000:ℚ) (4835695357225,4840943528064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/20557977600:ℚ) (2610681056614,2627116108341), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2764006278094,2780664906448)⟩,⟨powerIntervalFromScaled (134043977841165359/200000000000000000:ℚ) (5554298232714,5559176309799), powerIntervalFromScaled (702560065060535819/1000000000000000000:ℚ) (5952561124846,5957173061921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22216378083/34263296000:ℚ) (3956821109034,3974001024382), powerIntervalFromScaled (34066173967/51394944000:ℚ) (4147652282264,4164743994427)⟩,⟨powerIntervalFromScaled (106362396081585359/200000000000000000:ℚ) (3953721358201,3959202398699), powerIntervalFromScaled (567946059818535819/1000000000000000000:ℚ) (4354700661507,4360108737386)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626), powerIntervalFromScaled (25/64:ℚ) (1337723862777,1350357851364)⟩ ![
    ⟨⟨powerIntervalFromScaled (2585522461/4111595520:ℚ) (3705707801567,3722937903656), powerIntervalFromScaled (132058640609/205579776000:ℚ) (3878492612035,3895696401367)⟩,⟨powerIntervalFromScaled (286287003773462803/500000000000000000:ℚ) (4406944266082,4412338663740), powerIntervalFromScaled (606265437561800487/1000000000000000000:ℚ) (4793211262315,4798476540899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2764006278094,2780664906448), powerIntervalFromScaled (3856355581/6852659200:ℚ) (2922001182993,2938848565132)⟩,⟨powerIntervalFromScaled (334129395585212803/500000000000000000:ℚ) (5530432357659,5535325059439), powerIntervalFromScaled (700435589909100487/1000000000000000000:ℚ) (5926129233477,5930760095678)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34066173967/51394944000:ℚ) (4147652282264,4164743994427), powerIntervalFromScaled (69615561619/102789888000:ℚ) (4343278798046,4360237528261)⟩,⟨powerIntervalFromScaled (263059947428762803/500000000000000000:ℚ) (3891693114575,3897180167926), powerIntervalFromScaled (562070989492100487/1000000000000000000:ℚ) (4288666112929,4294090137758)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1337723862777,1350357851364), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (132058640609/205579776000:ℚ) (3878492612035,3895696401367), powerIntervalFromScaled (16855144771/25697472000:ℚ) (4055478124189,4072617679623)⟩,⟨powerIntervalFromScaled (142037431874308271/250000000000000000:ℚ) (4356995618857,4362403113441), powerIntervalFromScaled (601606176347527763/1000000000000000000:ℚ) (4739178111304,4744464335752)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/6852659200:ℚ) (2922001182993,2938848565132), powerIntervalFromScaled (296642737/513949440:ℚ) (3084682785497,3101682763445)⟩,⟨powerIntervalFromScaled (166310804778758271/250000000000000000:ℚ) (5493798032821,5498712884427), powerIntervalFromScaled (697255319251727763/1000000000000000000:ℚ) (5886631858996,5891290673139)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69615561619/102789888000:ℚ) (4343278798046,4360237528261), powerIntervalFromScaled (2962448971/4282912000:ℚ) (4543715137330,4560494945489)⟩,⟨powerIntervalFromScaled (129840500227658271/250000000000000000:ℚ) (3818458651206,3823950901891), powerIntervalFromScaled (555127557746427763/1000000000000000000:ℚ) (4211040331298,4216481162215)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB3T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB3T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076)⟩ ![
    ⟨⟨powerIntervalFromScaled (16855144771/25697472000:ℚ) (4055478124189,4072617679623), powerIntervalFromScaled (70203096643/102789888000:ℚ) (4422100162908,4438993576665)⟩,⟨powerIntervalFromScaled (272096781901428549/500000000000000000:ℚ) (4089723668799,4095186472238), powerIntervalFromScaled (1214786262918899/2000000000000000:ℚ) (4806318441897,4811578502116)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3084682785497,3101682763445), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3424172301094,3441363781092)⟩,⟨powerIntervalFromScaled (321978271680078549/500000000000000000:ℚ) (5237425477539,5242484996781), powerIntervalFromScaled (1408945330657299/2000000000000000:ℚ) (5976389073835,5980983800099)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2962448971/4282912000:ℚ) (4543715137330,4560494945489), powerIntervalFromScaled (37032601337/51394944000:ℚ) (4959073905387,4975353494616)⟩,⟨powerIntervalFromScaled (245278786003878549/500000000000000000:ℚ) (3511349133711,3516839858086), powerIntervalFromScaled (1117138860290699/2000000000000000:ℚ) (4249462957900,4254895734794)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076), powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163)⟩ ![
    ⟨⟨powerIntervalFromScaled (70203096643/102789888000:ℚ) (4422100162908,4438993576665), powerIntervalFromScaled (36492807101/51394944000:ℚ) (4805669623544,4822153626338)⟩,⟨powerIntervalFromScaled (132373419631867389/250000000000000000:ℚ) (3928420358598,3933904028434), powerIntervalFromScaled (591903057465239759/1000000000000000000:ℚ) (4627282075377,4632608740665)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3424172301094,3441363781092), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3782603813548,3799826752002)⟩,⟨powerIntervalFromScaled (157931591490267389/250000000000000000:ℚ) (5091909167100,5097042524958), powerIntervalFromScaled (691695843646639759/1000000000000000000:ℚ) (5817789011064,5822495597966)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37032601337/51394944000:ℚ) (4959073905387,4975353494616), powerIntervalFromScaled (19257907511/25697472000:ℚ) (5393839352397,5409421471574)⟩,⟨powerIntervalFromScaled (117691723500967389/250000000000000000:ℚ) (3305168973193,3310636367308), powerIntervalFromScaled (538205683217339759/1000000000000000000:ℚ) (4023767862457,4029240367448)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (36492807101/51394944000:ℚ) (4805669623544,4822153626338), powerIntervalFromScaled (1963766233/2569747200:ℚ) (5624017808010,5639163587646)⟩,⟨powerIntervalFromScaled (469101919497410653/1000000000000000000:ℚ) (3288005738523,3293470340684), powerIntervalFromScaled (589075828004334721/1000000000000000000:ℚ) (4594839632666,4600177272242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3782603813548,3799826752002), powerIntervalFromScaled (296642737/428291200:ℚ) (4556783303987,4573549993148)⟩,⟨powerIntervalFromScaled (575663278947210653/1000000000000000000:ℚ) (4441928784674,4447313505373), powerIntervalFromScaled (691382409003934721/1000000000000000000:ℚ) (5813915468537,5818624707461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19257907511/25697472000:ℚ) (5393839352397,5409421471574), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6322014844141,6335575824678)⟩,⟨powerIntervalFromScaled (399460695794210653/1000000000000000000:ℚ) (2596406400799,2601638654701), powerIntervalFromScaled (530258855119034721/1000000000000000000:ℚ) (3936765445147,3942248274551)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB3T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB3T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1963766233/2569747200:ℚ) (5624017808010,5639163587646), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9592486045502,9594351158700)⟩,⟨powerIntervalFromScaled (27349341409648941/250000000000000000:ℚ) (387111771385,388995565947), powerIntervalFromScaled (282644109599612769/500000000000000000:ℚ) (4324787167664,4330202654924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4556783303987,4573549993148), powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978)⟩,⟨powerIntervalFromScaled (56193304952698941/250000000000000000:ℚ) (1115319493766,1118977791531), powerIntervalFromScaled (336005834800762769/500000000000000000:ℚ) (5576132254104,5580996817553)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6322014844141,6335575824678), powerIntervalFromScaled (519/500:ℚ) (10826806200267,10830844895689)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (247744257793062769/500000000000000000:ℚ) (3563336823925,3568830534292)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB3T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB3T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB3T2Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9592486045502,9594351158700), powerIntervalFromScaled (15383866283/12848736000:ℚ) (14674957181422,14701406752794)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1712253376397/5000000000000:ℚ) (2070615439660,2075489159841)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978), powerIntervalFromScaled (296642737/256974720:ℚ) (13576607645378,13596110968789)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85789949885651059/250000000000000000:ℚ) (2076919196861,2081798306942)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10826806200267,10830844895689), powerIntervalFromScaled (8151707669/6424368000:ℚ) (16606600484304,16646192766724)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1342323191681/2500000000000:ℚ) (4009752754462,4015227113949)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (15383866283/12848736000:ℚ) (14674957181422,14701406752794), powerIntervalFromScaled (15788353/12092928:ℚ) (17646777845864,17693896071381)⟩,⟨powerIntervalFromScaled (100104319805778549/500000000000000000:ℚ) (940893512678,944219390778), powerIntervalFromScaled (583652397496834721/1000000000000000000:ℚ) (4532810340729,4538168009164)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13576607645378,13596110968789), powerIntervalFromScaled (3263070107/2569747200:ℚ) (16632505922384,16672281973939)⟩,⟨powerIntervalFromScaled (45186843003578549/500000000000000000:ℚ) (292361961666,293907827698), powerIntervalFromScaled (481490987752634721/1000000000000000000:ℚ) (3416398486136,3421880778284)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8151707669/6424368000:ℚ) (16606600484304,16646192766724), powerIntervalFromScaled (5928876341/4282912000:ℚ) (19990644854306,20055760563652)⟩,⟨powerIntervalFromScaled (196686484949878549/500000000000000000:ℚ) (2538469165267,2543670362790), powerIntervalFromScaled (819838846723934721/1000000000000000000:ℚ) (7468363328349,7471618768925)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066)⟩ ![
    ⟨⟨powerIntervalFromScaled (15788353/12092928:ℚ) (17646777845864,17693896071381), powerIntervalFromScaled (69883017809/51394944000:ℚ) (19242042563740,19301261001466)⟩,⟨powerIntervalFromScaled (221567288501390123/500000000000000000:ℚ) (3024056694555,3029461071771), powerIntervalFromScaled (664201537697627763/1000000000000000000:ℚ) (5481161376474,5486083784024)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2569747200:ℚ) (16632505922384,16672281973939), powerIntervalFromScaled (6822782951/5139494400:ℚ) (18284271748211,18336146868673)⟩,⟨powerIntervalFromScaled (170853692327390123/500000000000000000:ℚ) (2064014536032,2068882581507), powerIntervalFromScaled (567690124418327763/1000000000000000000:ℚ) (4351817291584,4357226095237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5928876341/4282912000:ℚ) (19990644854306,20055760563652), powerIntervalFromScaled (37056471731/25697472000:ℚ) (21807902963571,21887877161226)⟩,⟨powerIntervalFromScaled (338760638923490123/500000000000000000:ℚ) (5643441624363,5648263727748), powerIntervalFromScaled (922863153673627763/1000000000000000000:ℚ) (8887300092204,8888865369680)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (69883017809/51394944000:ℚ) (19242042563740,19301261001466), powerIntervalFromScaled (9083191921/6424368000:ℚ) (20910730810138,20983275950613)⟩,⟨powerIntervalFromScaled (21555384373861313/40000000000000000:ℚ) (4031228921045,4036700409040), powerIntervalFromScaled (778380324684189741/1000000000000000000:ℚ) (6920033724136,6923838344349)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/5139494400:ℚ) (18284271748211,18336146868673), powerIntervalFromScaled (296642737/214145600:ℚ) (20019227799602,20084571338426)⟩,⟨powerIntervalFromScaled (17724301111745313/40000000000000000:ℚ) (3023785446038,3029189744161), powerIntervalFromScaled (688509863465489741/1000000000000000000:ℚ) (5778453898720,5783187237116)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37056471731/25697472000:ℚ) (21807902963571,21887877161226), powerIntervalFromScaled (4817460677/3212184000:ℚ) (23709251141775,23805538752679)⟩,⟨powerIntervalFromScaled (31818825973185313/40000000000000000:ℚ) (7144450573771,7148037983432), powerIntervalFromScaled (1060606604890789741/1000000000000000000:ℚ) (10901734519044,10903141895884)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB3T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352)⟩ ![
    ⟨⟨powerIntervalFromScaled (9083191921/6424368000:ℚ) (20910730810138,20983275950613), powerIntervalFromScaled (75448052927/51394944000:ℚ) (22653216297754,22740350180400)⟩,⟨powerIntervalFromScaled (39518096120766207/62500000000000000:ℚ) (5098581047781,5103711154562), powerIntervalFromScaled (890494948975312221/1000000000000000000:ℚ) (8433041911530,8435187869351)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20019227799602,20084571338426), powerIntervalFromScaled (296642737/205579776:ℚ) (21837835744594,21918060854141)⟩,⟨powerIntervalFromScaled (33946202304916207/62500000000000000:ℚ) (4078085545096,4083550176507), powerIntervalFromScaled (808266016349412221/1000000000000000000:ℚ) (7313960173304,7317376527875)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/3212184000:ℚ) (23709251141775,23805538752679), powerIntervalFromScaled (13340966367/8565824000:ℚ) (25695119601843,25809216751738)⟩,⟨powerIntervalFromScaled (57008848193497457/62500000000000000:ℚ) (8735990066794,8737752699628), powerIntervalFromScaled (1197381606109112221/1000000000000000000:ℚ) (13025363852712,13030512411308)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352), powerIntervalFromScaled (19/32:ℚ) (3277266452893,3294395349510)⟩ ![
    ⟨⟨powerIntervalFromScaled (75448052927/51394944000:ℚ) (22653216297754,22740350180400), powerIntervalFromScaled (153678623413/102789888000:ℚ) (23552246418008,23647158766503)⟩,⟨powerIntervalFromScaled (76612596060650681/100000000000000000:ℚ) (6760534199001,6764486617596), powerIntervalFromScaled (453915928636357383/500000000000000000:ℚ) (8675402892830,8677243458368)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (21837835744594,21918060854141), powerIntervalFromScaled (296642737/201548800:ℚ) (22778648916005,22866858057657)⟩,⟨powerIntervalFromScaled (68458790529050681/100000000000000000:ℚ) (5730149410864,5734915053959), powerIntervalFromScaled (414900893194057383/500000000000000000:ℚ) (7602110210222,7605222412360)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13340966367/8565824000:ℚ) (25695119601843,25809216751738), powerIntervalFromScaled (81529011887/51394944000:ℚ) (26719879475311,26843454991774)⟩,⟨powerIntervalFromScaled (107031629101540681/100000000000000000:ℚ) (11048488129486,11050135374414), powerIntervalFromScaled (613730739899907383/500000000000000000:ℚ) (13508288752485,13514363786362)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3277266452893,3294395349510), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (153678623413/102789888000:ℚ) (23552246418008,23647158766503), powerIntervalFromScaled (39115285243/25697472000:ℚ) (24469860484715,24572879683915)⟩,⟨powerIntervalFromScaled (203284991664976073/250000000000000000:ℚ) (7378862126916,7382211429146), powerIntervalFromScaled (960023907765209283/1000000000000000000:ℚ) (9418110063701,9418953047091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/201548800:ℚ) (22778648916005,22866858057657), powerIntervalFromScaled (3856355581/2569747200:ℚ) (23740540799985,23837103078054)⟩,⟨powerIntervalFromScaled (183945054114901073/250000000000000000:ℚ) (6370720207795,6375009942248), powerIntervalFromScaled (886446247179109283/1000000000000000000:ℚ) (8376759954326,8378975356273)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81529011887/51394944000:ℚ) (26719879475311,26843454991774), powerIntervalFromScaled (20753056393/12848736000:ℚ) (27765924379293,27899367212655)⟩,⟨powerIntervalFromScaled (282475818097551073/250000000000000000:ℚ) (11962636461788,11965842150041), powerIntervalFromScaled (1292672660639209283/1000000000000000000:ℚ) (14574243576225,14582453912720)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB3T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (41/64:ℚ) (3855958126392,3873167421735)⟩ ![
    ⟨⟨powerIntervalFromScaled (39115285243/25697472000:ℚ) (24469860484715,24572879683915), powerIntervalFromScaled (18570870559/12092928000:ℚ) (24935650088051,25042847161925)⟩,⟨powerIntervalFromScaled (176504566297973157/200000000000000000:ℚ) (8322334643714,8324616662714), powerIntervalFromScaled (60258946322939149/62500000000000000:ℚ) (9477552927824,9478312200191)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (23740540799985,23837103078054), powerIntervalFromScaled (2076499159/1370531840:ℚ) (24229407944163,24330286803983)⟩,⟨powerIntervalFromScaled (161918172603373157/200000000000000000:ℚ) (7331583814683,7334982046324), powerIntervalFromScaled (55805444085801649/62500000000000000:ℚ) (8466352380649,8468456973892)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20753056393/12848736000:ℚ) (27765924379293,27899367212655), powerIntervalFromScaled (167507664829/102789888000:ℚ) (28296944356869,28435468216986)⟩,⟨powerIntervalFromScaled (242425844189533157/200000000000000000:ℚ) (13261433528932,13267031688590), powerIntervalFromScaled (81462827917070399/62500000000000000:ℚ) (14752136279549,14760714580945)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3855958126392,3873167421735), powerIntervalFromScaled (21/32:ℚ) (4060021534771,4077158959396)⟩ ![
    ⟨⟨powerIntervalFromScaled (18570870559/12092928000:ℚ) (24935650088051,25042847161925), powerIntervalFromScaled (159243658531/102789888000:ℚ) (25406101901934,25517560505675)⟩,⟨powerIntervalFromScaled (226524467528243119/250000000000000000:ℚ) (8651064045088,8652935740074), powerIntervalFromScaled (123654188576550069/125000000000000000:ℚ) (9842188798571,9842422534861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1370531840:ℚ) (24229407944163,24330286803983), powerIntervalFromScaled (15722065061/10278988800:ℚ) (24723564676742,24828854304395)⟩,⟨powerIntervalFromScaled (208868413931043119/250000000000000000:ℚ) (7678589910949,7681618624826), powerIntervalFromScaled (115045361060550069/125000000000000000:ℚ) (8851940526157,8853552269857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167507664829/102789888000:ℚ) (28296944356869,28435468216986), powerIntervalFromScaled (28165146419/17131648000:ℚ) (28833304261764,28977008192351)⟩,⟨powerIntervalFromScaled (310556824248693119/250000000000000000:ℚ) (13747390181922,13753933555782), powerIntervalFromScaled (166897284660000069/125000000000000000:ℚ) (15282783563154,15292478434412)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4060021534771,4077158959396), powerIntervalFromScaled (43/64:ℚ) (4269699893373,4286713570448)⟩ ![
    ⟨⟨powerIntervalFromScaled (159243658531/102789888000:ℚ) (25406101901934,25517560505675), powerIntervalFromScaled (321269834621/205579776000:ℚ) (25881221247911,25997025549143)⟩,⟨powerIntervalFromScaled (58094486722971843/62500000000000000:ℚ) (8981546021831,8982986427798), powerIntervalFromScaled (1014167986459709101/1000000000000000000:ℚ) (10208571845187,10208886930327)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15722065061/10278988800:ℚ) (24723564676742,24828854304395), powerIntervalFromScaled (31740772859/20557977600:ℚ) (25223017519851,25332812728523)⟩,⟨powerIntervalFromScaled (53828629065521843/62500000000000000:ℚ) (8029332687538,8031964135060), powerIntervalFromScaled (947746704397709101/1000000000000000000:ℚ) (9241653742462,9242741913870)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28165146419/17131648000:ℚ) (28833304261764,28977008192351), powerIntervalFromScaled (170474092199/102789888000:ℚ) (29375010217282,29523993855682)⟩,⟨powerIntervalFromScaled (79514501471909343/62500000000000000:ℚ) (14237347683388,14244870109770), powerIntervalFromScaled (1366864817113609101/1000000000000000000:ℚ) (15817896378284,15828745175351)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4269699893373,4286713570448), powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561)⟩ ![
    ⟨⟨powerIntervalFromScaled (321269834621/205579776000:ℚ) (25881221247911,25997025549143), powerIntervalFromScaled (16202617609/10278988800:ℚ) (26361013407227,26481248082638)⟩,⟨powerIntervalFromScaled (952763193897905591/1000000000000000000:ℚ) (9313625287515,9314614054843), powerIntervalFromScaled (1038945020988020163/1000000000000000000:ℚ) (10576600529823,10577487073574)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31740772859/20557977600:ℚ) (25223017519851,25332812728523), powerIntervalFromScaled (2669784633/1713164800:ℚ) (25727772942302,25842169167829)⟩,⟨powerIntervalFromScaled (886942821091905591/1000000000000000000:ℚ) (8383656464783,8385863387630), powerIntervalFromScaled (975037129507120163/1000000000000000000:ℚ) (9635333834014,9635868223392)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170474092199/102789888000:ℚ) (29375010217282,29523993855682), powerIntervalFromScaled (42989326471/25697472000:ℚ) (29922068300145,30076431873400)⟩,⟨powerIntervalFromScaled (1302142090835005591/1000000000000000000:ℚ) (14731163794477,14739698547136), powerIntervalFromScaled (1398463400064220163/1000000000000000000:ℚ) (16357328235992,16369367730183)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB3T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561), powerIntervalFromScaled (45/64:ℚ) (4705975210774,4722579849912)⟩ ![
    ⟨⟨powerIntervalFromScaled (16202617609/10278988800:ℚ) (26361013407227,26481248082638), powerIntervalFromScaled (326834869739/205579776000:ℚ) (26845483621483,26970233853499)⟩,⟨powerIntervalFromScaled (121981341703496709/125000000000000000:ℚ) (9647150869321,9647668260206), powerIntervalFromScaled (1063563097419208923/1000000000000000000:ℚ) (10946353182567,10947833177207)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (25727772942302,25842169167829), powerIntervalFromScaled (32334058333/20557977600:ℚ) (26237837360522,26356930657004)⟩,⟨powerIntervalFromScaled (114065835891934209/125000000000000000:ℚ) (8741410690511,8743166320249), powerIntervalFromScaled (1002232777769708923/1000000000000000000:ℚ) (10032778402733,10032827492395)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42989326471/25697472000:ℚ) (29922068300145,30076431873400), powerIntervalFromScaled (57813506523/34263296000:ℚ) (30474484541252,30634328862230)⟩,⟨powerIntervalFromScaled (166494527864971709/125000000000000000:ℚ) (15228699800366,15238279590558), powerIntervalFromScaled (1429972598292308923/1000000000000000000:ℚ) (16900936110064,16914202489683)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4705975210774,4722579849912), powerIntervalFromScaled (23/32:ℚ) (4932608142184,4948924597562)⟩ ![
    ⟨⟨powerIntervalFromScaled (326834869739/205579776000:ℚ) (26845483621483,26970233853499), powerIntervalFromScaled (164808693649/102789888000:ℚ) (27334637093269,27463988566777)⟩,⟨powerIntervalFromScaled (499386542102915411/500000000000000000:ℚ) (9981975867734,9982002752427), powerIntervalFromScaled (544010369066963397/500000000000000000:ℚ) (11317678366692,11319773163038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32334058333/20557977600:ℚ) (26237837360522,26356930657004), powerIntervalFromScaled (3263070107/2055797760:ℚ) (26753217139457,26877104174942)⟩,⟨powerIntervalFromScaled (469004229054865411/500000000000000000:ℚ) (9102449588562,9103727645926), powerIntervalFromScaled (514666149475213397/500000000000000000:ℚ) (10433324222088,10433985975638)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57813506523/34263296000:ℚ) (30474484541252,30634328862230), powerIntervalFromScaled (87461866627/51394944000:ℚ) (31032264926411,31197691389993)⟩,⟨powerIntervalFromScaled (680836588091365411/500000000000000000:ℚ) (15729820325107,15740477303764), powerIntervalFromScaled (730695510227763397/500000000000000000:ℚ) (17448580260096,17463109132177)⟩⟩])

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB3T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4932608142184,4948924597562), powerIntervalFromScaled (93/128:ℚ) (5048056125565,5064206951780)⟩ ![
    ⟨⟨powerIntervalFromScaled (164808693649/102789888000:ℚ) (27334637093269,27463988566777), powerIntervalFromScaled (132403458431/82231910400:ℚ) (27580971666029,27712656048253)⟩,⟨powerIntervalFromScaled (51734407779081059/50000000000000000:ℚ) (10513075764199,10513862281159), powerIntervalFromScaled (135916289654919063/125000000000000000:ℚ) (11307142128662,11309219225807)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (26753217139457,26877104174942), powerIntervalFromScaled (3856355581/2418585600:ℚ) (27012902264376,27139222610577)⟩,⟨powerIntervalFromScaled (48827308010021059/50000000000000000:ℚ) (9657255125037,9657757964102), powerIntervalFromScaled (128748371683969063/125000000000000000:ℚ) (10443062293214,10443739232224)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87461866627/51394944000:ℚ) (31032264926411,31197691389993), powerIntervalFromScaled (117110226731/68526592000:ℚ) (31313168531422,31481424270238)⟩,⟨powerIntervalFromScaled (70222546944791059/50000000000000000:ℚ) (16460191282565,16472460881757), powerIntervalFromScaled (183025892429731563/125000000000000000:ℚ) (17497938078992,17512582014075)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (5048056125565,5064206951780), powerIntervalFromScaled (47/64:ℚ) (5164927998811,5180898604926)⟩ ![
    ⟨⟨powerIntervalFromScaled (132403458431/82231910400:ℚ) (27580971666029,27712656048253), powerIntervalFromScaled (332399904857/205579776000:ℚ) (27828478986778,27962517885905)⟩,⟨powerIntervalFromScaled (523081205911999953/500000000000000000:ℚ) (10684582960202,10685640843551), powerIntervalFromScaled (219859509473332103/200000000000000000:ℚ) (11490210814002,11492597517343)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2418585600:ℚ) (27012902264376,27139222610577), powerIntervalFromScaled (10975781269/6852659200:ℚ) (27273918593447,27402696645687)⟩,⟨powerIntervalFromScaled (494677735829349953/500000000000000000:ℚ) (9843971991933,9844203108069), powerIntervalFromScaled (208663084668972103/200000000000000000:ℚ) (10641946249982,10642936283959)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117110226731/68526592000:ℚ) (31313168531422,31481424270238), powerIntervalFromScaled (176406946939/102789888000:ℚ) (31595415397058,31766525976383)⟩,⟨powerIntervalFromScaled (709691049181649953/500000000000000000:ℚ) (16717593995203,16730443613301), powerIntervalFromScaled (295939671282892103/200000000000000000:ℚ) (17770243314550,17785525783089)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5164927998811,5180898604926), powerIntervalFromScaled (95/128:ℚ) (5283225895601,5299001517867)⟩ ![
    ⟨⟨powerIntervalFromScaled (332399904857/205579776000:ℚ) (27828478986778,27962517885905), powerIntervalFromScaled (667582327273/411159552000:ℚ) (28077159695140,28213574781265)⟩,⟨powerIntervalFromScaled (1057594796509456277/1000000000000000000:ℚ) (10856340765137,10857674543360), powerIntervalFromScaled (1111223712628582341/1000000000000000000:ℚ) (11673580179008,11676281376446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/6852659200:ℚ) (27273918593447,27402696645687), powerIntervalFromScaled (66151330351/41115955200:ℚ) (27536266908194,27667527137357)⟩,⟨powerIntervalFromScaled (1002138757176356277/1000000000000000000:ℚ) (10031397439994,10031444458256), powerIntervalFromScaled (1056618948237782341/1000000000000000000:ℚ) (10841645795928,10842955809486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176406946939/102789888000:ℚ) (31595415397058,31766525976383), powerIntervalFromScaled (354297107563/205579776000:ℚ) (31879006259179,32052997315993)⟩,⟨powerIntervalFromScaled (1434288437537456277/1000000000000000000:ℚ) (16975834099360,16989271591621), powerIntervalFromScaled (1495165966101382341/1000000000000000000:ℚ) (18043465969894,18059395408562)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5283225895601,5299001517867), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (667582327273/411159552000:ℚ) (28077159695140,28213574781265), powerIntervalFromScaled (20948901401/12848736000:ℚ) (28327014428416,28465827433345)⟩,⟨powerIntervalFromScaled (213797030902510311/200000000000000000:ℚ) (11028332194839,11029946321170), powerIntervalFromScaled (1123108642313470831/1000000000000000000:ℚ) (11857232712969,11860253214399)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66151330351/41115955200:ℚ) (27536266908194,27667527137357), powerIntervalFromScaled (2076499159/1284873600:ℚ) (27799947987089,27933714939360)⟩,⟨powerIntervalFromScaled (202979175163590311/200000000000000000:ℚ) (10219324337709,10219655840506), powerIntervalFromScaled (1069897392914970831/1000000000000000000:ℚ) (11042143952861,11043780767610)⟩⟩,
    ⟨⟨powerIntervalFromScaled (354297107563/205579776000:ℚ) (31879006259179,32052997315993), powerIntervalFromScaled (3706045013/2141456000:ℚ) (32163941850962,32340839093721)⟩,⟨powerIntervalFromScaled (289833962183290311/200000000000000000:ℚ) (17234895741809,17248928893766), powerIntervalFromScaled (1510609808351070831/1000000000000000000:ℚ) (18317589761272,18334174535371)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB3T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB3T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB3T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB3T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (97/128:ℚ) (5524108197747,5539448876629)⟩ ![
    ⟨⟨powerIntervalFromScaled (20948901401/12848736000:ℚ) (28327014428416,28465827433345), powerIntervalFromScaled (673147362391/411159552000:ℚ) (28578043821597,28719276538657)⟩,⟨powerIntervalFromScaled (1080333332473024299/1000000000000000000:ℚ) (11200540472625,11202439325312), powerIntervalFromScaled (567476083825503021/500000000000000000:ℚ) (12041151110884,12044495648441)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (27799947987089,27933714939360), powerIntervalFromScaled (889928211/548212736:ℚ) (28064962605569,28201260902184)⟩,⟨powerIntervalFromScaled (1027626688340324299/1000000000000000000:ℚ) (10407967410301,10408589686562), powerIntervalFromScaled (541575302001853021/500000000000000000:ℚ) (11243423969822,11245394344451)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3706045013/2141456000:ℚ) (32163941850962,32340839093721), powerIntervalFromScaled (357263534933/205579776000:ℚ) (32450222902915,32630052111327)⟩,⟨powerIntervalFromScaled (1464026074727624299/1000000000000000000:ℚ) (17494763241535,17509399769149), powerIntervalFromScaled (763014862459003021/500000000000000000:ℚ) (18592598576053,18609846979645)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5524108197747,5539448876629), powerIntervalFromScaled (49/64:ℚ) (5646696774802,5661797155260)⟩ ![
    ⟨⟨powerIntervalFromScaled (673147362391/411159552000:ℚ) (28578043821597,28719276538657), powerIntervalFromScaled (13518597599/8223191040:ℚ) (28830248507387,28973922791230)⟩,⟨powerIntervalFromScaled (54581958937909253/50000000000000000:ℚ) (11372949024294,11375136906877), powerIntervalFromScaled (1146754121771268557/1000000000000000000:ℚ) (12225318268606,12228991496920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/548212736:ℚ) (28064962605569,28201260902184), powerIntervalFromScaled (33520629281/20557977600:ℚ) (28331311536067,28470165873057)⟩,⟨powerIntervalFromScaled (52016552857769253/50000000000000000:ℚ) (10597310491256,10598229768807), powerIntervalFromScaled (1096378429953968557/1000000000000000000:ℚ) (11445469316481,11447779946854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (357263534933/205579776000:ℚ) (32450222902915,32630052111327), powerIntervalFromScaled (179373374309/102789888000:ℚ) (32737850142903,32920637167699)⟩,⟨powerIntervalFromScaled (73942854344499253/50000000000000000:ℚ) (17755421085700,17770668635521), powerIntervalFromScaled (1541425559418168557/1000000000000000000:ℚ) (18868476468794,18886396724838)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5646696774802,5661797155260), powerIntervalFromScaled (99/128:ℚ) (5770719719522,5785564359984)⟩ ![
    ⟨⟨powerIntervalFromScaled (13518597599/8223191040:ℚ) (28830248507387,28973922791230), powerIntervalFromScaled (39924258677/24185856000:ℚ) (29083629116220,29229766882630)⟩,⟨powerIntervalFromScaled (68931408964229019/62500000000000000:ℚ) (11545541473350,11548022614935), powerIntervalFromScaled (579257169832676631/500000000000000000:ℚ) (12409717278180,12413723774634)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33520629281/20557977600:ℚ) (28331311536067,28470165873057), powerIntervalFromScaled (67337901299/41115955200:ℚ) (28598995548034,28740430695974)⟩,⟨powerIntervalFromScaled (65813052893479019/62500000000000000:ℚ) (10787337631924,10788560077601), powerIntervalFromScaled (554790360499876631/500000000000000000:ℚ) (11648263676839,11650921196086)⟩⟩,
    ⟨⟨powerIntervalFromScaled (179373374309/102789888000:ℚ) (32737850142903,32920637167699), powerIntervalFromScaled (120076654101/68526592000:ℚ) (33026824296168,33212595058882)⟩,⟨powerIntervalFromScaled (93353919186204019/62500000000000000:ℚ) (18016853925787,18032720075112), powerIntervalFromScaled (778398578645276631/500000000000000000:ℚ) (19145207657457,19163807917940)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5770719719522,5785564359984), powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776)⟩ ![
    ⟨⟨powerIntervalFromScaled (39924258677/24185856000:ℚ) (29083629116220,29229766882630), powerIntervalFromScaled (170373728767/102789888000:ℚ) (29338186276273,29486809501978)⟩,⟨powerIntervalFromScaled (139265409774821907/125000000000000000:ℚ) (11718301636398,11721080191938), powerIntervalFromScaled (585116329073511791/500000000000000000:ℚ) (12594331423363,12598675688351)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67337901299/41115955200:ℚ) (28598995548034,28740430695974), powerIntervalFromScaled (5636212003/3426329600:ℚ) (28868015407967,29012056211726)⟩,⟨powerIntervalFromScaled (133207490172496907/125000000000000000:ℚ) (10978033095264,10979564815033), powerIntervalFromScaled (561378664560911791/500000000000000000:ℚ) (11851790943204,11854801921825)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120076654101/68526592000:ℚ) (33026824296168,33212595058882), powerIntervalFromScaled (90428293997/51394944000:ℚ) (33317146085346,33505926578093)⟩,⟨powerIntervalFromScaled (188555349524171907/125000000000000000:ℚ) (18279046573862,18295538830900), powerIntervalFromScaled (786072182879261791/500000000000000000:ℚ) (19422776519740,19442064865819)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB3T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776), powerIntervalFromScaled (101/128:ℚ) (6023076855082,6037363027214)⟩ ![
    ⟨⟨powerIntervalFromScaled (170373728767/102789888000:ℚ) (29338186276273,29486809501978), powerIntervalFromScaled (684277432627/411159552000:ℚ) (29593920613489,29745051335973)⟩,⟨powerIntervalFromScaled (562650618205702217/500000000000000000:ℚ) (11891213518723,11894293569299), powerIntervalFromScaled (11819089158156551/10000000000000000:ℚ) (12779144175322,12783830632512)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (28868015407967,29012056211726), powerIntervalFromScaled (67931186773/41115955200:ℚ) (29138371879429,29285043257923)⟩,⟨powerIntervalFromScaled (539142074790402217/500000000000000000:ℚ) (11169381349871,11171228388950), powerIntervalFromScaled (11359081080106551/10000000000000000:ℚ) (12056035210412,12059406156383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (90428293997/51394944000:ℚ) (33317146085346,33505926578093), powerIntervalFromScaled (363196389673/205579776000:ℚ) (33608816230491,33800632515745)⟩,⟨powerIntervalFromScaled (761598608659352217/500000000000000000:ℚ) (18541983998970,18559109803001), powerIntervalFromScaled (15874670337928551/10000000000000000:ℚ) (19701167589544,19721152031683)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (6023076855082,6037363027214), powerIntervalFromScaled (51/64:ℚ) (6151415073691,6165398188783)⟩ ![
    ⟨⟨powerIntervalFromScaled (684277432627/411159552000:ℚ) (29593920613489,29745051335973), powerIntervalFromScaled (343529975093/205579776000:ℚ) (29850832751590,30004493068904)⟩,⟨powerIntervalFromScaled (1136436272998029873/1000000000000000000:ℚ) (12064261310047,12067646863153), powerIntervalFromScaled (596771476509828971/500000000000000000:ℚ) (12964139188475,12969172185075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67931186773/41115955200:ℚ) (29138371879429,29285043257923), powerIntervalFromScaled (6822782951/4111595520:ℚ) (29410065723073,29559392669023)⟩,⟨powerIntervalFromScaled (1090881399592029873/1000000000000000000:ℚ) (11361367064253,11363535407243), powerIntervalFromScaled (574516456515778971/500000000000000000:ℚ) (12260980770319,12264718129197)⟩⟩,
    ⟨⟨powerIntervalFromScaled (363196389673/205579776000:ℚ) (33608816230491,33800632515745), powerIntervalFromScaled (3575290229/2015488000:ℚ) (33901835449089,34096713659471)⟩,⟨powerIntervalFromScaled (1537925834698229873/1000000000000000000:ℚ) (18805651323672,18823418045215), powerIntervalFromScaled (801382506038178971/500000000000000000:ℚ) (19980365553574,20001054031687)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6151415073691,6165398188783), powerIntervalFromScaled (103/128:ℚ) (6281195716151,6294859675176)⟩ ![
    ⟨⟨powerIntervalFromScaled (343529975093/205579776000:ℚ) (29850832751590,30004493068904), powerIntervalFromScaled (137968493549/82231910400:ℚ) (30108923312097,30265135382671)⟩,⟨powerIntervalFromScaled (143441030556134707/125000000000000000:ℚ) (12237429380430,12241124370260), powerIntervalFromScaled (1205134611822039621/1000000000000000000:ℚ) (13149300296519,13154684103544)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (29410065723073,29559392669023), powerIntervalFromScaled (22841490749/13705318400:ℚ) (29683097696672,29835105276355)⟩,⟨powerIntervalFromScaled (137931442699672207/125000000000000000:ℚ) (11553975101354,11556470672364), powerIntervalFromScaled (1162131601190439621/1000000000000000000:ℚ) (12466612106506,12470722261544)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3575290229/2015488000:ℚ) (33901835449089,34096713659471), powerIntervalFromScaled (366162817043/205579776000:ℚ) (34196204456086,34394170794139)⟩,⟨powerIntervalFromScaled (194078564274872207/125000000000000000:ℚ) (19070033820672,19088448761649), powerIntervalFromScaled (1618038152968839621/1000000000000000000:ℚ) (20260355248037,20281755631630)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6281195716151,6294859675176), powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576)⟩ ![
    ⟨⟨powerIntervalFromScaled (137968493549/82231910400:ℚ) (30108923312097,30265135382671), powerIntervalFromScaled (86578123163/51394944000:ℚ) (30368192914342,30526978956805)⟩,⟨powerIntervalFromScaled (36205531524503783/31250000000000000:ℚ) (12410702276353,12414710564090), powerIntervalFromScaled (1216683735965867881/1000000000000000000:ℚ) (13334611508576,13340350321119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22841490749/13705318400:ℚ) (29683097696672,29835105276355), powerIntervalFromScaled (8602639373/5139494400:ℚ) (29957468555135,30112181908146)⟩,⟨powerIntervalFromScaled (17437413238150329/15625000000000000:ℚ) (11747190513326,11750019176111), powerIntervalFromScaled (1175204031099967881/1000000000000000000:ℚ) (12672913889201,12677403161466)⟩⟩,
    ⟨⟨powerIntervalFromScaled (366162817043/205579776000:ℚ) (34196204456086,34394170794139), powerIntervalFromScaled (45955753841/25697472000:ℚ) (34491923963900,34693004701879)⟩,⟨powerIntervalFromScaled (1530571409358419/976562500000000:ℚ) (19335116909608,19354187303512), powerIntervalFromScaled (1633286310473267881/1000000000000000000:ℚ) (20541121655466,20563241743784)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB3T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB3T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576), powerIntervalFromScaled (209/256:ℚ) (6478575532789,6491730219415)⟩ ![
    ⟨⟨powerIntervalFromScaled (86578123163/51394944000:ℚ) (30368192914342,30526978956805), powerIntervalFromScaled (1388032488167/822319104000:ℚ) (30498270049065,30658351428219)⟩,⟨powerIntervalFromScaled (235412673264197973/200000000000000000:ℚ) (12702344362618,12706888130695), powerIntervalFromScaled (1215022866815088921/1000000000000000000:ℚ) (13307911254942,13313598677962)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (29957468555135,30112181908146), powerIntervalFromScaled (9195924847/5482127360:ℚ) (30095156301323,30251231991192)⟩,⟨powerIntervalFromScaled (227198186080057973/200000000000000000:ℚ) (12057325040009,12060698275782), powerIntervalFromScaled (1174310923112388921/1000000000000000000:ℚ) (12658785068014,12663248214584)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45955753841/25697472000:ℚ) (34491923963900,34693004701879), powerIntervalFromScaled (736775275141/411159552000:ℚ) (34640290377559,34842938189323)⟩,⟨powerIntervalFromScaled (317887294255357973/200000000000000000:ℚ) (19737040875925,19757115447174), powerIntervalFromScaled (1633481542925488921/1000000000000000000:ℚ) (20544724469497,20566853830668)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (209/256:ℚ) (6478575532789,6491730219415), powerIntervalFromScaled (105/128:ℚ) (6545092142344,6558068847941)⟩ ![
    ⟨⟨powerIntervalFromScaled (1388032488167/822319104000:ℚ) (30498270049065,30658351428219), powerIntervalFromScaled (695407502863/411159552000:ℚ) (30628642175491,30790024468483)⟩,⟨powerIntervalFromScaled (1182590138993041371/1000000000000000000:ℚ) (12789953076014,12794659671043), powerIntervalFromScaled (1220729962591217259/1000000000000000000:ℚ) (13399730230175,13405594711148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5482127360:ℚ) (30095156301323,30251231991192), powerIntervalFromScaled (69117757721/41115955200:ℚ) (30233179050534,30390623389545)⟩,⟨powerIntervalFromScaled (1142278764218841371/1000000000000000000:ℚ) (12155376434104,12158924341496), powerIntervalFromScaled (1180789854697417259/1000000000000000000:ℚ) (12761394462106,12766047879888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (736775275141/411159552000:ℚ) (34640290377559,34842938189323), powerIntervalFromScaled (123043081471/68526592000:ℚ) (34788994682444,34993216162101)⟩,⟨powerIntervalFromScaled (1596792171842441371/1000000000000000000:ℚ) (19871208502502,19891621025351), powerIntervalFromScaled (1641049131953017259/1000000000000000000:ℚ) (20684531482269,20707021405877)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6545092142344,6558068847941), powerIntervalFromScaled (211/256:ℚ) (6611970824532,6624765404189)⟩ ![
    ⟨⟨powerIntervalFromScaled (695407502863/411159552000:ℚ) (30628642175491,30790024468483), powerIntervalFromScaled (278719504657/164463820800:ℚ) (30759309370429,30921998161879)⟩,⟨powerIntervalFromScaled (1188106047684110659/1000000000000000000:ℚ) (12877580547059,12882450903126), powerIntervalFromScaled (153303290048488683/125000000000000000:ℚ) (13491576692778,13497619227676)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69117757721/41115955200:ℚ) (30233179050534,30390623389545), powerIntervalFromScaled (138532158179/82231910400:ℚ) (30371536896336,30530356205870)⟩,⟨powerIntervalFromScaled (1148559735188410659/1000000000000000000:ℚ) (12253572936585,12257296961428), powerIntervalFromScaled (148407765598376183/125000000000000000:ℚ) (12864161378048,12869006597869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123043081471/68526592000:ℚ) (34788994682444,34993216162101), powerIntervalFromScaled (739741702511/411159552000:ℚ) (34938036966906,35143838717220)⟩,⟨powerIntervalFromScaled (1604141298379410659/1000000000000000000:ℚ) (20005544951953,20026297212083), powerIntervalFromScaled (206076296990251183/125000000000000000:ℚ) (20824522486964,20847374866850)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (211/256:ℚ) (6611970824532,6624765404189), powerIntervalFromScaled (53/64:ℚ) (6679211820244,6691820109276)⟩ ![
    ⟨⟨powerIntervalFromScaled (278719504657/164463820800:ℚ) (30759309370429,30921998161879), powerIntervalFromScaled (349095010211/205579776000:ℚ) (30890271710554,31054272592546)⟩,⟨powerIntervalFromScaled (298402768784988689/250000000000000000:ℚ) (12965224902519,12970259944645), powerIntervalFromScaled (308027980335737723/250000000000000000:ℚ) (13583448712132,13589670287589)⟩⟩,
    ⟨⟨powerIntervalFromScaled (138532158179/82231910400:ℚ) (30371536896336,30530356205870), powerIntervalFromScaled (11569066743/6852659200:ℚ) (30510229932126,30670430542647)⟩,⟨powerIntervalFromScaled (288708456932663689/250000000000000000:ℚ) (12351912743137,12355814323733), powerIntervalFromScaled (298431929088262723/250000000000000000:ℚ) (12967083969480,12972122514476)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739741702511/411159552000:ℚ) (34938036966906,35143838717220), powerIntervalFromScaled (185306229049/102789888000:ℚ) (35087417319141,35294805951515)⟩,⟨powerIntervalFromScaled (402870958696913689/250000000000000000:ℚ) (20140048450381,20161142224945), powerIntervalFromScaled (414041314309962723/250000000000000000:ℚ) (20964695663344,20987912384661)⟩⟩]))

private theorem secondRRRLRLLChecked : secondRRRLRLL.check smallRowParametersB3T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6679211820244,6691820109276), powerIntervalFromScaled (213/256:ℚ) (6746815369390,6759233183410)⟩ ![
    ⟨⟨powerIntervalFromScaled (349095010211/205579776000:ℚ) (30890271710554,31054272592546), powerIntervalFromScaled (1399162558403/822319104000:ℚ) (31021529272409,31186847844475)⟩,⟨powerIntervalFromScaled (119910520419543771/100000000000000000:ℚ) (13052884279319,13058084923480), powerIntervalFromScaled (309446686672601091/250000000000000000:ℚ) (13675344367759,13681745961085)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (30510229932126,30670430542647), powerIntervalFromScaled (139125443653/82231910400:ℚ) (30649258251122,30810846502163)⟩,⟨powerIntervalFromScaled (116110102635263771/100000000000000000:ℚ) (12450394060132,12454474627261), powerIntervalFromScaled (300046653114801091/250000000000000000:ℚ) (13070160400643,13075393786267)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185306229049/102789888000:ℚ) (35087417319141,35294805951515), powerIntervalFromScaled (247569376627/137053184000:ℚ) (35237135827193,35446117961657)⟩,⟨powerIntervalFromScaled (161881976505413771/100000000000000000:ℚ) (20274717232358,20296154289997), powerIntervalFromScaled (415928439602151091/250000000000000000:ℚ) (21105049199634,21128632138847)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (213/256:ℚ) (6746815369390,6759233183410), powerIntervalFromScaled (107/128:ℚ) (6814781710908,6827004845896)⟩ ![
    ⟨⟨powerIntervalFromScaled (1399162558403/822319104000:ℚ) (31021529272409,31186847844475), powerIntervalFromScaled (700972537981/411159552000:ℚ) (31153082132405,31319724001517)⟩,⟨powerIntervalFromScaled (150573552221756747/125000000000000000:ℚ) (13140556824451,13145923977597), powerIntervalFromScaled (124345077776095909/100000000000000000:ℚ) (13767261749240,13773844328442)⟩⟩,
    ⟨⟨powerIntervalFromScaled (139125443653/82231910400:ℚ) (30649258251122,30810846502163), powerIntervalFromScaled (13942208639/8223191040:ℚ) (30788621946375,30951604186520)⟩,⟨powerIntervalFromScaled (145920164455669247/125000000000000000:ℚ) (12549015104476,12553276081407), powerIntervalFromScaled (120663879626125909/100000000000000000:ℚ) (13173388846265,13178818580298)⟩⟩,
    ⟨⟨powerIntervalFromScaled (247569376627/137053184000:ℚ) (35237135827193,35446117961657), powerIntervalFromScaled (372095671783/205579776000:ℚ) (35387192578950,35597774844151)⟩,⟨powerIntervalFromScaled (203268634156556747/125000000000000000:ℚ) (20409549540858,20431331641706), powerIntervalFromScaled (167125586202435909/100000000000000000:ℚ) (21245581292434,21269532317338)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6814781710908,6827004845896), powerIntervalFromScaled (215/256:ℚ) (6883111082774,6895135315147)⟩ ![
    ⟨⟨powerIntervalFromScaled (700972537981/411159552000:ℚ) (31153082132405,31319724001517), powerIntervalFromScaled (82631034913/48371712000:ℚ) (31284930366818,31452901147377)⟩,⟨powerIntervalFromScaled (1210060698886687957/1000000000000000000:ℚ) (13228240694865,13233775254935), powerIntervalFromScaled (312275998995078937/250000000000000000:ℚ) (13859198956105,13865963479903)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13942208639/8223191040:ℚ) (30788621946375,30951604186520), powerIntervalFromScaled (46572909709/27410636800:ℚ) (30928321110758,31092703697632)⟩,⟨powerIntervalFromScaled (1173614680283687957/1000000000000000000:ℚ) (12647774103493,12652216905994), powerIntervalFromScaled (303271062751453937/250000000000000000:ℚ) (13276767491431,13282395073986)⟩⟩,
    ⟨⟨powerIntervalFromScaled (372095671783/205579776000:ℚ) (35387192578950,35597774844151), powerIntervalFromScaled (745674557251/411159552000:ℚ) (35537587662148,35749776695334)⟩,⟨powerIntervalFromScaled (1633471743541187957/1000000000000000000:ℚ) (20544543627145,20566672522846), powerIntervalFromScaled (419697887694003937/250000000000000000:ℚ) (21386290146632,21410611116355)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (215/256:ℚ) (6883111082774,6895135315147), powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688)⟩ ![
    ⟨⟨powerIntervalFromScaled (82631034913/48371712000:ℚ) (31284930366818,31452901147377), powerIntervalFromScaled (35187752777/20557977600:ℚ) (31417074051796,31586379365618)⟩,⟨powerIntervalFromScaled (75970126914428933/62500000000000000:ℚ) (13315934057367,13321636913311), powerIntervalFromScaled (627373191434229397/500000000000000000:ℚ) (13951154097734,13958101515579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46572909709/27410636800:ℚ) (30928321110758,31092703697632), powerIntervalFromScaled (17501921483/10278988800:ℚ) (31068355836975,31234145137226)⟩,⟨powerIntervalFromScaled (73741319064053933/62500000000000000:ℚ) (12746669294786,12751295331130), powerIntervalFromScaled (609761480014629397/500000000000000000:ℚ) (13380294531446,13386121454979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (745674557251/411159552000:ℚ) (35537587662148,35749776695334), powerIntervalFromScaled (31131573789/17131648000:ℚ) (35688321164374,35902123611380)⟩,⟨powerIntervalFromScaled (102549235010241433/62500000000000000:ℚ) (20679697750714,20702175184426), powerIntervalFromScaled (843160403722329397/500000000000000000:ℚ) (21527173975326,21551866740341)⟩⟩]))

private theorem secondRRRLRLRChecked : secondRRRLRLR.check smallRowParametersB3T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRRLRL : SmallRowFastTree := .split secondRRRLRLL secondRRRLRLR

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB3T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLRLLChecked secondRRRLRLRChecked

private def secondRRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688), powerIntervalFromScaled (217/256:ℚ) (7020859864689,7032473543167)⟩ ![
    ⟨⟨powerIntervalFromScaled (35187752777/20557977600:ℚ) (31417074051796,31586379365618), powerIntervalFromScaled (1410292628639/822319104000:ℚ) (31549513263353,31720158739662)⟩,⟨powerIntervalFromScaled (1220972396190200577/1000000000000000000:ℚ) (13403635088528,13409507120326), powerIntervalFromScaled (1260377920038967079/1000000000000000000:ℚ) (14043125293268,14050256545358)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (31068355836975,31234145137226), powerIntervalFromScaled (140312014601/82231910400:ℚ) (31208726217560,31375928606845)⟩,⟨powerIntervalFromScaled (1186100574708100577/1000000000000000000:ℚ) (12845698926112,12850509597089), powerIntervalFromScaled (1225954906757267079/1000000000000000000:ℚ) (13483968171721,13489995921039)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31131573789/17131648000:ℚ) (35688321164374,35902123611380), powerIntervalFromScaled (748640984621/411159552000:ℚ) (35839393173061,36054815688298)⟩,⟨powerIntervalFromScaled (1648097107448000577/1000000000000000000:ℚ) (20815010179198,20837837885611), powerIntervalFromScaled (1693843614902567079/1000000000000000000:ℚ) (21668230999738,21693297401876)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (217/256:ℚ) (7020859864689,7032473543167), powerIntervalFromScaled (109/128:ℚ) (7090279745951,7101681734358)⟩ ![
    ⟨⟨powerIntervalFromScaled (1410292628639/822319104000:ℚ) (31549513263353,31720158739662), powerIntervalFromScaled (706537573099/411159552000:ℚ) (31682248077374,31854239352788)⟩,⟨powerIntervalFromScaled (613205889416741349/500000000000000000:ℚ) (13491341974587,13497384053264), powerIntervalFromScaled (1265998589197686159/1000000000000000000:ℚ) (14135110671501,14142426688803)⟩⟩,
    ⟨⟨powerIntervalFromScaled (140312014601/82231910400:ℚ) (31208726217560,31375928606845), powerIntervalFromScaled (23434776223/13705318400:ℚ) (31349432344873,31518054207846)⟩,⟨powerIntervalFromScaled (596166537127091349/500000000000000000:ℚ) (12944861255267,12949857954193), powerIntervalFromScaled (1232380074703486159/1000000000000000000:ℚ) (13587786627639,13594016679908)⟩⟩,
    ⟨⟨powerIntervalFromScaled (748640984621/411159552000:ℚ) (35839393173061,36054815688298), powerIntervalFromScaled (375062099153/205579776000:ℚ) (35990803775490,36207853021934)⟩,⟨powerIntervalFromScaled (827699884902141349/500000000000000000:ℚ) (20950479188290,20973658893632), powerIntervalFromScaled (1701359956112286159/1000000000000000000:ℚ) (21809459449136,21834901321590)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7090279745951,7101681734358), powerIntervalFromScaled (219/256:ℚ) (7160063600002,7171249597176)⟩ ![
    ⟨⟨powerIntervalFromScaled (706537573099/411159552000:ℚ) (31682248077374,31854239352788), powerIntervalFromScaled (1415857663757/822319104000:ℚ) (31815278569614,31988621288133)⟩,⟨powerIntervalFromScaled (153980020239182457/125000000000000000:ℚ) (13579052911346,13585265898994), powerIntervalFromScaled (1271608372142151681/1000000000000000000:ℚ) (14227108370796,14234610075058)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23434776223/13705318400:ℚ) (31349432344873,31518054207846), powerIntervalFromScaled (5636212003/3289276416:ℚ) (31490474311109,31660522041403)⟩,⟨powerIntervalFromScaled (149819823582919957/125000000000000000:ℚ) (13044154549941,13049338662666), powerIntervalFromScaled (1238798447469151681/1000000000000000000:ℚ) (13691748124446,13698181949197)⟩⟩,
    ⟨⟨powerIntervalFromScaled (375062099153/205579776000:ℚ) (35990803775490,36207853021934), powerIntervalFromScaled (250535803997/137053184000:ℚ) (36142553058794,36361235707969)⟩,⟨powerIntervalFromScaled (207836966465632457/125000000000000000:ℚ) (21086103061653,21109636483700), powerIntervalFromScaled (1708869814125751681/1000000000000000000:ℚ) (21950857560754,21976676728091)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (219/256:ℚ) (7160063600002,7171249597176), powerIntervalFromScaled (55/64:ℚ) (7230211660126,7241177345678)⟩ ![
    ⟨⟨powerIntervalFromScaled (1415857663757/822319104000:ℚ) (31815278569614,31988621288133), powerIntervalFromScaled (354660045329/205579776000:ℚ) (31948604815697,32123304628696)⟩,⟨powerIntervalFromScaled (618628764433318809/500000000000000000:ℚ) (13666766104089,13673150853887), powerIntervalFromScaled (638603625380487231/500000000000000000:ℚ) (14319116538994,14326804842769)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3289276416:ℚ) (31490474311109,31660522041403), powerIntervalFromScaled (2076499159/1209292800:ℚ) (31631852208289,31803332208505)⟩,⟨powerIntervalFromScaled (602388551508068809/500000000000000000:ℚ) (13143577087624,13148949992545), powerIntervalFromScaled (622605004370937231/500000000000000000:ℚ) (13795850897124,13802489956266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (250535803997/137053184000:ℚ) (36142553058794,36361235707969), powerIntervalFromScaled (188272656419/102789888000:ℚ) (36294641109955,36514963841923)⟩,⟨powerIntervalFromScaled (834992488892318809/500000000000000000:ℚ) (21221880090853,21245768938945), powerIntervalFromScaled (858186586041837231/500000000000000000:ℚ) (22092423579715,22118621857886)⟩⟩]))

private theorem secondRRRLRRLChecked : secondRRRLRRL.check smallRowParametersB3T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7230211660126,7241177345678), powerIntervalFromScaled (221/256:ℚ) (7300724158695,7311465193071)⟩ ![
    ⟨⟨powerIntervalFromScaled (354660045329/205579776000:ℚ) (31948604815697,32123304628696), powerIntervalFromScaled (11371381591/6578552832:ℚ) (32082226891118,32258289457333)⟩,⟨powerIntervalFromScaled (1242663863212276401/1000000000000000000:ℚ) (13754479767487,13761037123716), powerIntervalFromScaled (641397603516275553/500000000000000000:ℚ) (14411133333318,14419009139976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (31631852208289,31803332208505), powerIntervalFromScaled (47166195183/27410636800:ℚ) (31773566128269,31946484809959)⟩,⟨powerIntervalFromScaled (1210988602471476401/1000000000000000000:ℚ) (13243127155472,13248690223538), powerIntervalFromScaled (625807371147575553/500000000000000000:ℚ) (13900093190281,13906938938107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (188272656419/102789888000:ℚ) (36294641109955,36514963841923), powerIntervalFromScaled (44386696433/24185856000:ℚ) (36447068015808,36669037519154)⟩,⟨powerIntervalFromScaled (1677267492638076401/1000000000000000000:ℚ) (21357808575282,21382054550329), powerIntervalFromScaled (861935006607325553/500000000000000000:ℚ) (22234155758959,22260734955307)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (221/256:ℚ) (7300724158695,7311465193071), powerIntervalFromScaled (111/128:ℚ) (7371601327172,7382113351723)⟩ ![
    ⟨⟨powerIntervalFromScaled (11371381591/6578552832:ℚ) (32082226891118,32258289457333), powerIntervalFromScaled (712102608217/411159552000:ℚ) (32216144871246,32393575856763)⟩,⟨powerIntervalFromScaled (1248059148551349013/1000000000000000000:ℚ) (13842192125503,13848922923567), powerIntervalFromScaled (257674444604884709/200000000000000000:ℚ) (14503156920286,14511221124036)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47166195183/27410636800:ℚ) (31773566128269,31946484809959), powerIntervalFromScaled (70897614143/41115955200:ℚ) (31915616162736,32089979946391)⟩,⟨powerIntervalFromScaled (1217193072266449013/1000000000000000000:ℚ) (13342803050196,13348557644922), powerIntervalFromScaled (251602526397444709/200000000000000000:ℚ) (14004473258034,14011527141231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44386696433/24185856000:ℚ) (36447068015808,36669037519154), powerIntervalFromScaled (126009508841/68526592000:ℚ) (36599833863035,36823456834858)⟩,⟨powerIntervalFromScaled (1684543261020349013/1000000000000000000:ℚ) (21493886822076,21518491616571), powerIntervalFromScaled (346272064166784709/200000000000000000:ℚ) (22376052359155,22403014272427)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7371601327172,7382113351723), powerIntervalFromScaled (223/256:ℚ) (7442843396123,7453122033166)⟩ ![
    ⟨⟨powerIntervalFromScaled (712102608217/411159552000:ℚ) (32216144871246,32393575856763), powerIntervalFromScaled (1426987733993/822319104000:ℚ) (32350358831317,32529163909563)⟩,⟨powerIntervalFromScaled (626721684283251673/500000000000000000:ℚ) (13929901411312,13936806477759), powerIntervalFromScaled (323484570223110183/250000000000000000:ℚ) (14595185475625,14603438961531)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70897614143/41115955200:ℚ) (31915616162736,32089979946391), powerIntervalFromScaled (142091871023/82231910400:ℚ) (32058002403211,32233817718244)⟩,⟨powerIntervalFromScaled (611695248857751673/500000000000000000:ℚ) (13442603077953,13448550555427), powerIntervalFromScaled (316100915440135183/250000000000000000:ℚ) (14108989363902,14116252821556)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126009508841/68526592000:ℚ) (36599833863035,36823456834858), powerIntervalFromScaled (757540266731/411159552000:ℚ) (36752938738175,36978221884070)⟩,⟨powerIntervalFromScaled (845906133872701673/500000000000000000:ℚ) (21630113146036,21655078444066), powerIntervalFromScaled (434711019585785183/250000000000000000:ℚ) (22518111648639,22545458068995)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (223/256:ℚ) (7442843396123,7453122033166), powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105)⟩ ![
    ⟨⟨powerIntervalFromScaled (1426987733993/822319104000:ℚ) (32350358831317,32529163909563), powerIntervalFromScaled (44680320361/25697472000:ℚ) (32484868846443,32665053698174)⟩,⟨powerIntervalFromScaled (251763301404069451/200000000000000000:ℚ) (14017605867207,14024686019742), powerIntervalFromScaled (1299493362880005413/1000000000000000000:ℚ) (14687217184184,14695660828184)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142091871023/82231910400:ℚ) (32058002403211,32233817718244), powerIntervalFromScaled (296642737/171316480:ℚ) (32200724941046,32377998225782)⟩,⟨powerIntervalFromScaled (245916172841949451/200000000000000000:ℚ) (13542525554231,13548667263124), powerIntervalFromScaled (1270787815640805413/1000000000000000000:ℚ) (14213639780691,14221114244299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (757540266731/411159552000:ℚ) (36752938738175,36978221884070), powerIntervalFromScaled (23719483763/12848736000:ℚ) (36906382727615,37133332761666)⟩,⟨powerIntervalFromScaled (339814899541229451/200000000000000000:ℚ) (21766485869571,21791813346828), powerIntervalFromScaled (1746321269229205413/1000000000000000000:ℚ) (22660331903336,22688064612357)⟩⟩]))

private theorem secondRRRLRRRChecked : secondRRRLRRR.check smallRowParametersB3T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split secondRRRLRRL secondRRRLRRR

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB3T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLRRLChecked secondRRRLRRRChecked

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB3T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB3T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105), powerIntervalFromScaled (225/256:ℚ) (7586423153255,7596221806424)⟩ ![
    ⟨⟨powerIntervalFromScaled (44680320361/25697472000:ℚ) (32484868846443,32665053698174), powerIntervalFromScaled (1432552769111/822319104000:ℚ) (32619674991607,32801245304897)⟩,⟨powerIntervalFromScaled (158022318469458993/125000000000000000:ℚ) (14105303744518,14112559792029), powerIntervalFromScaled (1305037451317223051/1000000000000000000:ℚ) (14779250239849,14787884908773)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (32200724941046,32377998225782), powerIntervalFromScaled (142685156497/82231910400:ℚ) (32343783867431,32522521569088)⟩,⟨powerIntervalFromScaled (154470519651996493/125000000000000000:ℚ) (13642568803738,13648906085316), powerIntervalFromScaled (1277165077736323051/1000000000000000000:ℚ) (14318422790390,14326109683869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23719483763/12848736000:ℚ) (36906382727615,37133332761666), powerIntervalFromScaled (253502231367/137053184000:ℚ) (37060165917597,37288789562360)⟩,⟨powerIntervalFromScaled (213291241984108993/125000000000000000:ℚ) (21903003322608,21928694646398), powerIntervalFromScaled (1753791877063523051/1000000000000000000:ℚ) (22802711406687,22830832177388)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (225/256:ℚ) (7586423153255,7596221806424), powerIntervalFromScaled (113/128:ℚ) (7658761298139,7668313317195)⟩ ![
    ⟨⟨powerIntervalFromScaled (1432552769111/822319104000:ℚ) (32619674991607,32801245304897), powerIntervalFromScaled (143533528667/82231910400:ℚ) (32754777341667,32937738811897)⟩,⟨powerIntervalFromScaled (253905894938787409/200000000000000000:ℚ) (14192993303524,14200426046098), powerIntervalFromScaled (262114105724057381/200000000000000000:ℚ) (14871282845467,14880109397054)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142685156497/82231910400:ℚ) (32343783867431,32522521569088), powerIntervalFromScaled (71490899617/41115955200:ℚ) (32487179273387,32667387848067)⟩,⟨powerIntervalFromScaled (248388072455267409/200000000000000000:ℚ) (13742731160301,13749265348432), powerIntervalFromScaled (256707086447457381/200000000000000000:ℚ) (14423336684069,14431237423764)⟩⟩,
    ⟨⟨powerIntervalFromScaled (253502231367/137053184000:ℚ) (37060165917597,37288789562360), powerIntervalFromScaled (380994953893/205579776000:ℚ) (37214288394218,37444592380711)⟩,⟨powerIntervalFromScaled (342715713458587409/200000000000000000:ℚ) (22039663842525,22065720671783), powerIntervalFromScaled (352251177100337381/200000000000000000:ℚ) (22945248449588,22973759046424)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7658761298139,7668313317195), powerIntervalFromScaled (227/256:ℚ) (7731465256916,7740766188682)⟩ ![
    ⟨⟨powerIntervalFromScaled (143533528667/82231910400:ℚ) (32754777341667,32937738811897), powerIntervalFromScaled (1438117804229/822319104000:ℚ) (32890175971352,33074534301200)⟩,⟨powerIntervalFromScaled (637434635917609771/500000000000000000:ℚ) (14280672813378,14288283042319), powerIntervalFromScaled (1316092577290163109/1000000000000000000:ℚ) (14963313212749,14972332495667)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71490899617/41115955200:ℚ) (32487179273387,32667387848067), powerIntervalFromScaled (47759480657/27410636800:ℚ) (32630911249774,32812597162445)⟩,⟨powerIntervalFromScaled (624054732503609771/500000000000000000:ℚ) (13843010966754,13849743387921), powerIntervalFromScaled (1289898863414663109/1000000000000000000:ℚ) (14528379761768,14536495756459)⟩⟩,
    ⟨⟨powerIntervalFromScaled (380994953893/205579776000:ℚ) (37214288394218,37444592380711), powerIntervalFromScaled (763473121471/411159552000:ℚ) (37368750243425,37600741311115)⟩,⟨powerIntervalFromScaled (860410188545159771/500000000000000000:ℚ) (22176465774090,22202889759387), powerIntervalFromScaled (1768713278281663109/1000000000000000000:ℚ) (23087941330300,23116843509179)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (227/256:ℚ) (7731465256916,7740766188682), powerIntervalFromScaled (57/64:ℚ) (7804535255767,7813580628348)⟩ ![
    ⟨⟨powerIntervalFromScaled (1438117804229/822319104000:ℚ) (32890175971352,33074534301200), powerIntervalFromScaled (360225080447/205579776000:ℚ) (33025870955266,33211631854696)⟩,⟨powerIntervalFromScaled (320049480814256097/250000000000000000:ℚ) (14368340552019,14376129049867), powerIntervalFromScaled (330400894978109899/250000000000000000:ℚ) (15055339562204,15064552416067)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47759480657/27410636800:ℚ) (32630911249774,32812597162445), powerIntervalFromScaled (35893771177/20557977600:ℚ) (32774979887285,32958149611770)⟩,⟨powerIntervalFromScaled (313567862774806097/250000000000000000:ℚ) (13943406574848,13950338548156), powerIntervalFromScaled (324063838904959899/250000000000000000:ℚ) (14633550332400,14641882983316)⟩⟩,
    ⟨⟨powerIntervalFromScaled (763473121471/411159552000:ℚ) (37368750243425,37600741311115), powerIntervalFromScaled (63746361263/34263296000:ℚ) (37523551551024,37757236447814)⟩,⟨powerIntervalFromScaled (432013837616081097/250000000000000000:ℚ) (22313407469380,22340200252935), powerIntervalFromScaled (444041009806059899/250000000000000000:ℚ) (23230788354404,23260083862695)⟩⟩]))

private theorem secondRRRRLLLChecked : secondRRRRLLL.check smallRowParametersB3T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7804535255767,7813580628348), powerIntervalFromScaled (229/256:ℚ) (7877971520018,7886756842865)⟩ ![
    ⟨⟨powerIntervalFromScaled (360225080447/205579776000:ℚ) (33025870955266,33211631854696), powerIntervalFromScaled (1443682839347/822319104000:ℚ) (33161862367889,33349031554141)⟩,⟨powerIntervalFromScaled (257103082622711363/200000000000000000:ℚ) (14455994806087,14463962346640), powerIntervalFromScaled (1327103519156511177/1000000000000000000:ℚ) (15147360123058,15156767378445)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (32774979887285,32958149611770), powerIntervalFromScaled (28774345489/16446382080:ℚ) (32919385276453,33104045295412)⟩,⟨powerIntervalFromScaled (252085261263091363/200000000000000000:ℚ) (14043916345130,14051049182317), powerIntervalFromScaled (1302604893283611177/1000000000000000000:ℚ) (14738846713651,14747397414473)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63746361263/34263296000:ℚ) (37523551551024,37757236447814), powerIntervalFromScaled (766439548841/411159552000:ℚ) (37678692402674,37914077884889)⟩,⟨powerIntervalFromScaled (347056694537871363/200000000000000000:ℚ) (22450487287717,22477650503411), powerIntervalFromScaled (1783608152231311177/1000000000000000000:ℚ) (23373787834712,23403478411256)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (229/256:ℚ) (7877971520018,7886756842865), powerIntervalFromScaled (115/128:ℚ) (7951774274145,7960295038115)⟩ ![
    ⟨⟨powerIntervalFromScaled (1443682839347/822319104000:ℚ) (33161862367889,33349031554141), powerIntervalFromScaled (723232678453/411159552000:ℚ) (33298150283574,33486733481151)⟩,⟨powerIntervalFromScaled (258164345127141913/200000000000000000:ℚ) (14543633870864,14551781219195), powerIntervalFromScaled (666296188887095079/500000000000000000:ℚ) (15239373133168,15248975611639)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28774345489/16446382080:ℚ) (32919385276453,33104045295412), powerIntervalFromScaled (24028061697/13705318400:ℚ) (33064127507644,33250284312567)⟩,⟨powerIntervalFromScaled (253314803298421913/200000000000000000:ℚ) (14144538646864,14151873652312), powerIntervalFromScaled (654473730457895079/500000000000000000:ℚ) (14844267231885,14853037368760)⟩⟩,
    ⟨⟨powerIntervalFromScaled (766439548841/411159552000:ℚ) (37678692402674,37914077884889), powerIntervalFromScaled (383961381263/205579776000:ℚ) (37834172883888,38071265716268)⟩,⟨powerIntervalFromScaled (348500945822841913/200000000000000000:ℚ) (22587703595605,22615238868988), powerIntervalFromScaled (895522800642945079/500000000000000000:ℚ) (23516938091220,23547025466339)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7951774274145,7960295038115), powerIntervalFromScaled (231/256:ℚ) (8025943741786,8034195419200)⟩ ![
    ⟨⟨powerIntervalFromScaled (723232678453/411159552000:ℚ) (33298150283574,33486733481151), powerIntervalFromScaled (289849574893/164463820800:ℚ) (33434734776551,33624737717212)⟩,⟨powerIntervalFromScaled (405036514103011/312500000000000:ℚ) (14631256050177,14639583962653), powerIntervalFromScaled (267614027720028499/200000000000000000:ℚ) (15331376838961,15341175353077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24028061697/13705318400:ℚ) (33064127507644,33250284312567), powerIntervalFromScaled (144465012919/82231910400:ℚ) (33209206671068,33396866762253)⟩,⟨powerIntervalFromScaled (795446604710397/625000000000000:ℚ) (14245271857919,14252810328664), powerIntervalFromScaled (263056608620848499/200000000000000000:ℚ) (14949810222044,14958801173590)⟩⟩,
    ⟨⟨powerIntervalFromScaled (383961381263/205579776000:ℚ) (37834172883888,38071265716268), powerIntervalFromScaled (256468658737/137053184000:ℚ) (37989993080038,38228800035720)⟩,⟨powerIntervalFromScaled (1093574440725647/625000000000000:ℚ) (22725054766657,22752963714961), powerIntervalFromScaled (359695274090188499/200000000000000000:ℚ) (23660237451029,23690723346538)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (231/256:ℚ) (8025943741786,8034195419200), powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450)⟩ ![
    ⟨⟨powerIntervalFromScaled (289849574893/164463820800:ℚ) (33434734776551,33624737717212), powerIntervalFromScaled (10676694059/6046464000:ℚ) (33571615920925,33763044343671)⟩,⟨powerIntervalFromScaled (26028015119524879/20000000000000000:ℚ) (14718859656328,14727368880631), powerIntervalFromScaled (671768392274817283/500000000000000000:ℚ) (15423369495335,15433364848679)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144465012919/82231910400:ℚ) (33209206671068,33396866762253), powerIntervalFromScaled (18095206957/10278988800:ℚ) (33354622856768,33543792743314)⟩,⟨powerIntervalFromScaled (25576958908558879/20000000000000000:ℚ) (14346114364681,14353857590423), powerIntervalFromScaled (660805812256967283/500000000000000000:ℚ) (15055474027550,15064687164870)⟩⟩,
    ⟨⟨powerIntervalFromScaled (256468658737/137053184000:ℚ) (37989993080038,38228800035720), powerIntervalFromScaled (96361148737/51394944000:ℚ) (38146153076351,38386680936859)⟩,⟨powerIntervalFromScaled (35138531726498879/20000000000000000:ℚ) (22862539181531,22890823413680), powerIntervalFromScaled (902950221934217283/500000000000000000:ℚ) (23803684248280,23834570377494)⟩⟩]))

private theorem secondRRRRLLRChecked : secondRRRRLLR.check smallRowParametersB3T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRRLL : SmallRowFastTree := .split secondRRRRLLL secondRRRRLLR

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB3T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLLChecked secondRRRRLLRChecked

private def secondRRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450), powerIntervalFromScaled (233/256:ℚ) (8175383707983,8183083555423)⟩ ![
    ⟨⟨powerIntervalFromScaled (10676694059/6046464000:ℚ) (33571615920925,33763044343671), powerIntervalFromScaled (1454812909583/822319104000:ℚ) (33708793790676,33901653441742)⟩,⟨powerIntervalFromScaled (1306673442631003713/1000000000000000000:ℚ) (14806443010027,14815134285171), powerIntervalFromScaled (1348992298619133171/1000000000000000000:ℚ) (15515349365611,15525542352801)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (33354622856768,33543792743314), powerIntervalFromScaled (48352766131/27410636800:ℚ) (33500376154629,33691062354420)⟩,⟨powerIntervalFromScaled (1284974136215303713/1000000000000000000:ℚ) (14447064561958,14455013825069), powerIntervalFromScaled (1327933189886933171/1000000000000000000:ℚ) (15161257000226,15170693686912)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96361148737/51394944000:ℚ) (38146153076351,38386680936859), powerIntervalFromScaled (772372403581/411159552000:ℚ) (38302652957913,38544908513144)⟩,⟨powerIntervalFromScaled (1764127158173603713/1000000000000000000:ℚ) (23000155227873,23028816344497), powerIntervalFromScaled (1813317805759333171/1000000000000000000:ℚ) (23947276824101,23978564891846)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (233/256:ℚ) (8175383707983,8183083555423), powerIntervalFromScaled (117/128:ℚ) (8250654649666,8258071716919)⟩ ![
    ⟨⟨powerIntervalFromScaled (1454812909583/822319104000:ℚ) (33708793790676,33901653441742), powerIntervalFromScaled (728797713571/411159552000:ℚ) (33846268459664,34040565092507)⟩,⟨powerIntervalFromScaled (1311934889622361289/1000000000000000000:ℚ) (14894004440301,14902878496654), powerIntervalFromScaled (1354436663885165073/1000000000000000000:ℚ) (15607314721445,15617706128157)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48352766131/27410636800:ℚ) (33500376154629,33691062354420), powerIntervalFromScaled (14535494113/8223191040:ℚ) (33646466654377,33838675694066)⟩,⟨powerIntervalFromScaled (1291093126017661289/1000000000000000000:ℚ) (14548120852882,14556277428420), powerIntervalFromScaled (1334247724041065073/1000000000000000000:ℚ) (15267157500191,15276819092335)⟩⟩,
    ⟨⟨powerIntervalFromScaled (772372403581/411159552000:ℚ) (38302652957913,38544908513144), powerIntervalFromScaled (128975936211/68526592000:ℚ) (38459492809665,38703482857881)⟩,⟨powerIntervalFromScaled (1771320806346061289/1000000000000000000:ℚ) (23137901300244,23166940893686), powerIntervalFromScaled (1820728440422565073/1000000000000000000:ℚ) (24091013526539,24122705229163)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8250654649666,8258071716919), powerIntervalFromScaled (235/256:ℚ) (8326293191126,8333422876979)⟩ ![
    ⟨⟨powerIntervalFromScaled (728797713571/411159552000:ℚ) (33846268459664,34040565092507), powerIntervalFromScaled (1460377944701/822319104000:ℚ) (33984040001624,34179779376913)⟩,⟨powerIntervalFromScaled (1317185081552355149/1000000000000000000:ℚ) (14981542284447,14990599843747), powerIntervalFromScaled (679934931751557423/500000000000000000:ℚ) (15699263842757,15709854445741)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (33646466654377,33838675694066), powerIntervalFromScaled (145651583867/82231910400:ℚ) (33792894445575,33986632860575)⟩,⟨powerIntervalFromScaled (1297204901023655149/1000000000000000000:ℚ) (14649281648831,14657646804548), powerIntervalFromScaled (670277605934657423/500000000000000000:ℚ) (15373173895771,15383061741979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (128975936211/68526592000:ℚ) (38459492809665,38703482857881), powerIntervalFromScaled (775338830951/411159552000:ℚ) (38616672716408,38862404064221)⟩,⟨powerIntervalFromScaled (1778507516552455149/1000000000000000000:ℚ) (23275775800063,23305195454394), powerIntervalFromScaled (914066166116957423/500000000000000000:ℚ) (24234892710491,24266989735873)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (235/256:ℚ) (8326293191126,8333422876979), powerIntervalFromScaled (59/64:ℚ) (8402299551891,8409137236896)⟩ ![
    ⟨⟨powerIntervalFromScaled (1460377944701/822319104000:ℚ) (33984040001624,34179779376913), powerIntervalFromScaled (73158023113/41115955200:ℚ) (34122108490168,34319296375774)⟩,⟨powerIntervalFromScaled (41325750096714843/31250000000000000:ℚ) (15069054887938,15078296663315), powerIntervalFromScaled (682645940353656053/500000000000000000:ℚ) (15791195017666,15801985584766)⟩⟩,
    ⟨⟨powerIntervalFromScaled (145651583867/82231910400:ℚ) (33792894445575,33986632860575), powerIntervalFromScaled (12162352217/6852659200:ℚ) (33939659617631,34134933952097)⟩,⟨powerIntervalFromScaled (20364210117030859/15625000000000000:ℚ) (14750545369323,14759120365675), powerIntervalFromScaled (673427819169806053/500000000000000000:ℚ) (15479304563424,15489420004818)⟩⟩,
    ⟨⟨powerIntervalFromScaled (775338830951/411159552000:ℚ) (38616672716408,38862404064221), powerIntervalFromScaled (194205511159/102789888000:ℚ) (38774192762802,39021672225160)⟩,⟨powerIntervalFromScaled (55802727330414843/31250000000000000:ℚ) (23413777135545,23443578426572), powerIntervalFromScaled (917764732822956053/500000000000000000:ℚ) (24378912737652,24411416765214)⟩⟩]))

private theorem secondRRRRLRLChecked : secondRRRRLRL.check smallRowParametersB3T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8402299551891,8409137236896), powerIntervalFromScaled (237/256:ℚ) (8478673950690,8485214997218)⟩ ![
    ⟨⟨powerIntervalFromScaled (73158023113/41115955200:ℚ) (34122108490168,34319296375774), powerIntervalFromScaled (1465942979819/822319104000:ℚ) (34260473998788,34459116169774)⟩,⟨powerIntervalFromScaled (663825819497761679/500000000000000000:ℚ) (15156540604361,15165967300355), powerIntervalFromScaled (1370702698810203821/1000000000000000000:ℚ) (15883106542424,15894097832594)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (33939659617631,34134933952097), powerIntervalFromScaled (8602639373/4837171200:ℚ) (34086762259793,34283579066610)⟩,⟨powerIntervalFromScaled (654703375870911679/500000000000000000:ℚ) (14851910441944,14860696532104), powerIntervalFromScaled (1353148988493803821/1000000000000000000:ℚ) (15585547887644,15595892257875)⟩⟩,
    ⟨⟨powerIntervalFromScaled (194205511159/102789888000:ℚ) (38774192762802,39021672225160), powerIntervalFromScaled (259435086107/137053184000:ℚ) (38932053033364,39181287433542)⟩,⟨powerIntervalFromScaled (896430033129461679/500000000000000000:ℚ) (23551903721642,23582088216921), powerIntervalFromScaled (1842919825187003821/1000000000000000000:ℚ) (24523071976455,24555984677168)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (237/256:ℚ) (8478673950690,8485214997218), powerIntervalFromScaled (119/128:ℚ) (8555416605454,8561656357757)⟩ ![
    ⟨⟨powerIntervalFromScaled (1465942979819/822319104000:ℚ) (34260473998788,34459116169774), powerIntervalFromScaled (734362748689/411159552000:ℚ) (34399136600854,34599238839462)⟩,⟨powerIntervalFromScaled (1332867974070900867/1000000000000000000:ℚ) (15243997795350,15253610107933), powerIntervalFromScaled (137610230120083939/100000000000000000:ℚ) (15974996721330,15986189484655)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/4837171200:ℚ) (34086762259793,34283579066610), powerIntervalFromScaled (73270756039/41115955200:ℚ) (34234202461149,34432568301922)⟩,⟨powerIntervalFromScaled (1315496800171400867/1000000000000000000:ℚ) (14953375302253,14962373732117), powerIntervalFromScaled (135943524744683939/100000000000000000:ℚ) (15691902260873,15702476886132)⟩⟩,
    ⟨⟨powerIntervalFromScaled (259435086107/137053184000:ℚ) (38932053033364,39181287433542), powerIntervalFromScaled (22934955059/12092928000:ℚ) (39090253612473,39341249782061)⟩,⟨powerIntervalFromScaled (1800025877528500867/1000000000000000000:ℚ) (23690153979975,23720723238821), powerIntervalFromScaled (185030339546073939/100000000000000000:ℚ) (24667368802007,24700691838405)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8555416605454,8561656357757), powerIntervalFromScaled (239/256:ℚ) (8632527733324,8638461517591)⟩ ![
    ⟨⟨powerIntervalFromScaled (734362748689/411159552000:ℚ) (34399136600854,34599238839462), powerIntervalFromScaled (1471508014937/822319104000:ℚ) (34538096369614,34739664465257)⟩,⟨powerIntervalFromScaled (1338072993208180521/1000000000000000000:ℚ) (15331424830520,15341223447110), powerIntervalFromScaled (690745335672628937/500000000000000000:ℚ) (16066863866681,16078258844397)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (34234202461149,34432568301922), powerIntervalFromScaled (9789210321/5482127360:ℚ) (34381980310635,34581901755670)⟩,⟨powerIntervalFromScaled (1321579579237680521/1000000000000000000:ℚ) (15054938393696,15064150401897), powerIntervalFromScaled (682857200193278937/500000000000000000:ℚ) (15798366083426,15809172282450)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22934955059/12092928000:ℚ) (39090253612473,39341249782061), powerIntervalFromScaled (781271685691/411159552000:ℚ) (39248794584368,39501559363257)⟩,⟨powerIntervalFromScaled (1807184694370080521/1000000000000000000:ℚ) (23828526338787,23859481912285), powerIntervalFromScaled (928840080572628937/500000000000000000:ℚ) (24811801596033,24845536622222)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (239/256:ℚ) (8632527733324,8638461517591), powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072)⟩ ![
    ⟨⟨powerIntervalFromScaled (1471508014937/822319104000:ℚ) (34538096369614,34739664465257), powerIntervalFromScaled (92143158281/51394944000:ℚ) (34677353378196,34880393127448)⟩,⟨powerIntervalFromScaled (20988541896315713/15625000000000000:ℚ) (15418820087392,15428805686878), powerIntervalFromScaled (346716948196396461/250000000000000000:ℚ) (16158706298706,16170304223212)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9789210321/5482127360:ℚ) (34381980310635,34581901755670), powerIntervalFromScaled (9195924847/5139494400:ℚ) (34530095897025,34731579525321)⟩,⟨powerIntervalFromScaled (41489221108322051/31250000000000000:ℚ) (15156598167536,15166024985453), powerIntervalFromScaled (342996608143221461/250000000000000000:ℚ) (15904937763408,15915976847490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (781271685691/411159552000:ℚ) (39248794584368,39501559363257), powerIntervalFromScaled (16307393737/8565824000:ℚ) (39407676033148,39662216269518)⟩,⟨powerIntervalFromScaled (14174503928434419/7812500000000000:ℚ) (23967019232880,23998362663900), powerIntervalFromScaled (466262526748146461/250000000000000000:ℚ) (24956368746820,24990517408486)⟩⟩]))

private theorem secondRRRRLRRChecked : secondRRRRLRR.check smallRowParametersB3T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split secondRRRRLRL secondRRRRLRR

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB3T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRRLRLChecked secondRRRRLRRChecked

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB3T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072), powerIntervalFromScaled (241/256:ℚ) (8787856273042,8793164027831)⟩ ![
    ⟨⟨powerIntervalFromScaled (92143158281/51394944000:ℚ) (34677353378196,34880393127448), powerIntervalFromScaled (295414610011/164463820800:ℚ) (34816907699607,35021424906193)⟩,⟨powerIntervalFromScaled (1348449023565125961/1000000000000000000:ℚ) (15506181951336,15516355204094), powerIntervalFromScaled (1392233649139035229/1000000000000000000:ℚ) (16250522345486,16262323940372)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (34530095897025,34731579525321), powerIntervalFromScaled (147431440289/82231910400:ℚ) (34678549308942,34881601708172)⟩,⟨powerIntervalFromScaled (1333723275448025961/1000000000000000000:ℚ) (15258353082753,15267995934522), powerIntervalFromScaled (1378251329336935229/1000000000000000000:ℚ) (16011615716624,16022888989627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16307393737/8565824000:ℚ) (39407676033148,39662216269518), powerIntervalFromScaled (784238113061/411159552000:ℚ) (39566898042773,39823220593084)⟩,⟨powerIntervalFromScaled (1821481289060325961/1000000000000000000:ℚ) (24105631103558,24137363926759), powerIntervalFromScaled (1872413217828135229/1000000000000000000:ℚ) (25101068649160,25135632583584)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (241/256:ℚ) (8787856273042,8793164027831), powerIntervalFromScaled (121/128:ℚ) (8866074115283,8871061772785)⟩ ![
    ⟨⟨powerIntervalFromScaled (295414610011/164463820800:ℚ) (34816907699607,35021424906193), powerIntervalFromScaled (739927783807/411159552000:ℚ) (34956759406737,35162759881519)⟩,⟨powerIntervalFromScaled (270724000981101667/200000000000000000:ℚ) (15593508815499,15603870383413), powerIntervalFromScaled (698794112048613351/500000000000000000:ℚ) (16342310342900,16354316322958)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147431440289/82231910400:ℚ) (34678549308942,34881601708172), powerIntervalFromScaled (24621347171/13705318400:ℚ) (34827340634850,35031968401353)⟩,⟨powerIntervalFromScaled (267956833167801667/200000000000000000:ℚ) (15360201605979,15370061708503), powerIntervalFromScaled (692254538040313351/500000000000000000:ℚ) (16118398366509,16129907124871)⟩⟩,
    ⟨⟨powerIntervalFromScaled (784238113061/411159552000:ℚ) (39566898042773,39823220593084), powerIntervalFromScaled (392860663373/205579776000:ℚ) (39726460697066,39984572426041)⟩,⟨powerIntervalFromScaled (365723807844421667/200000000000000000:ℚ) (24244360398565,24276484140413), powerIntervalFromScaled (939884739274713351/500000000000000000:ℚ) (25245899704286,25280880540349)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8866074115283,8871061772785), powerIntervalFromScaled (243/256:ℚ) (8944661291426,8949324106141)⟩ ![
    ⟨⟨powerIntervalFromScaled (739927783807/411159552000:ℚ) (34956759406737,35162759881519), powerIntervalFromScaled (1482638085173/822319104000:ℚ) (35096908572352,35304398133324)⟩,⟨powerIntervalFromScaled (1358779610548285571/1000000000000000000:ℚ) (15680799080748,15691349617229), powerIntervalFromScaled (1402931501426051373/1000000000000000000:ℚ) (16434068634562,16446279705808)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (34827340634850,35031968401353), powerIntervalFromScaled (148024725763/82231910400:ℚ) (34976469963061,35182679701826)⟩,⟨powerIntervalFromScaled (1345837733359585571/1000000000000000000:ℚ) (15462142211409,15472220774369), powerIntervalFromScaled (1390759658276251373/1000000000000000000:ℚ) (16225284144052,16237029676795)⟩⟩,
    ⟨⟨powerIntervalFromScaled (392860663373/205579776000:ℚ) (39726460697066,39984572426041), powerIntervalFromScaled (262401513477/137053184000:ℚ) (39886364079709,40146271860330)⟩,⟨powerIntervalFromScaled (1835749739581185571/1000000000000000000:ℚ) (24383205572040,24415721750816), powerIntervalFromScaled (1887118874126651373/1000000000000000000:ℚ) (25390860319835,25426259678031)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (243/256:ℚ) (8944661291426,8949324106141), powerIntervalFromScaled (61/64:ℚ) (9023618014760,9027951223400)⟩ ![
    ⟨⟨powerIntervalFromScaled (1482638085173/822319104000:ℚ) (35096908572352,35304398133324), powerIntervalFromScaled (371355150683/205579776000:ℚ) (35237355269104,35446339741378)⟩,⟨powerIntervalFromScaled (6819639128618027/5000000000000000:ℚ) (15768051155601,15778791305608), powerIntervalFromScaled (704131732482490703/500000000000000000:ℚ) (16525795571762,16538212431454)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148024725763/82231910400:ℚ) (34976469963061,35182679701826), powerIntervalFromScaled (1483213685/822319104:ℚ) (35125937381730,35333735706383)⟩,⟨powerIntervalFromScaled (6759419823972527/5000000000000000:ℚ) (15564173380734,15574471606599), powerIntervalFromScaled (698501530732740703/500000000000000000:ℚ) (16332271487710,16344255076453)⟩⟩,
    ⟨⟨powerIntervalFromScaled (262401513477/137053184000:ℚ) (39886364079709,40146271860330), powerIntervalFromScaled (197171938529/102789888000:ℚ) (40046608274252,40308318987739)⟩,⟨powerIntervalFromScaled (9214366882296527/5000000000000000:ℚ) (24522165084456,24555075210265), powerIntervalFromScaled (947230694800540703/500000000000000000:ℚ) (25535948909779,25571768402223)⟩⟩]))

private theorem secondRRRRRLLChecked : secondRRRRRLL.check smallRowParametersB3T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9023618014760,9027951223400), powerIntervalFromScaled (245/256:ℚ) (9102944497814,9106943319368)⟩ ![
    ⟨⟨powerIntervalFromScaled (371355150683/205579776000:ℚ) (35237355269104,35446339741378), powerIntervalFromScaled (1488203120291/822319104000:ℚ) (35378099569523,35588584785320)⟩,⟨powerIntervalFromScaled (171133079466073751/125000000000000000:ℚ) (15855263456170,15866193856225), powerIntervalFromScaled (35339602465638239/25000000000000000:ℚ) (16617489513387,16630112850044)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (35125937381730,35333735706383), powerIntervalFromScaled (49539337079/27410636800:ℚ) (35275742978862,35485136511654)⟩,⟨powerIntervalFromScaled (169740355873898751/125000000000000000:ℚ) (15666293603047,15676812687085), powerIntervalFromScaled (35080981781473239/25000000000000000:ℚ) (16439358843339,16451581762307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (197171938529/102789888000:ℚ) (40046608274252,40308318987739), powerIntervalFromScaled (790170967801/411159552000:ℚ) (40207193364103,40470713899909)⟩,⟨powerIntervalFromScaled (231248742030423751/125000000000000000:ℚ) (24661237402567,24694542977355), powerIntervalFromScaled (47544925252110739/25000000000000000:ℚ) (25681163894368,25717405124810)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (245/256:ℚ) (9102944497814,9106943319368), powerIntervalFromScaled (123/128:ℚ) (9182640952376,9186300588154)⟩ ![
    ⟨⟨powerIntervalFromScaled (1488203120291/822319104000:ℚ) (35378099569523,35588584785320), powerIntervalFromScaled (29819712757/16446382080:ℚ) (35519141546022,35731133344664)⟩,⟨powerIntervalFromScaled (687095012963380787/500000000000000000:ℚ) (15942434406098,15953555684312), powerIntervalFromScaled (709446693196206517/500000000000000000:ℚ) (16709148825893,16721979319316)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49539337079/27410636800:ℚ) (35275742978862,35485136511654), powerIntervalFromScaled (74457326987/41115955200:ℚ) (35425886842306,35636882214098)⟩,⟨powerIntervalFromScaled (681977183430330787/500000000000000000:ℚ) (15768501374793,15779242505082), powerIntervalFromScaled (704734136667906517/500000000000000000:ℚ) (16546544664122,16559008180153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (790170967801/411159552000:ℚ) (40207193364103,40470713899909), powerIntervalFromScaled (131942363581/68526592000:ℚ) (40368119432536,40633456688332)⟩,⟨powerIntervalFromScaled (928549702692380787/500000000000000000:ℚ) (24800420999355,24834123516916), powerIntervalFromScaled (954562860379606517/500000000000000000:ℚ) (25826503700098,25863168263929)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9182640952376,9186300588154), powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189)⟩ ![
    ⟨⟨powerIntervalFromScaled (29819712757/16446382080:ℚ) (35519141546022,35731133344664), powerIntervalFromScaled (187068834121/102789888000:ℚ) (35802118816324,36017141326967)⟩,⟨powerIntervalFromScaled (1370272516197213659/1000000000000000000:ℚ) (15875792978518,15886768267550), powerIntervalFromScaled (179813361892276357/125000000000000000:ℚ) (17049143956045,17062749412276)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (35425886842306,35636882214098), powerIntervalFromScaled (6229497477/3426329600:ℚ) (35727189718768,35941408695528)⟩,⟨powerIntervalFromScaled (1360947045825613659/1000000000000000000:ℚ) (15717514032736,15728144268602), powerIntervalFromScaled (178866703999288857/125000000000000000:ℚ) (16917604963142,16930909381623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131942363581/68526592000:ℚ) (40368119432536,40633456688332), powerIntervalFromScaled (99327576107/51394944000:ℚ) (40690994837567,40959986259174)⟩,⟨powerIntervalFromScaled (1855170304848613659/1000000000000000000:ℚ) (24762629928203,24796224551922), powerIntervalFromScaled (241598923544863857/125000000000000000:ℚ) (26297610090830,26335655249047)⟩⟩])

private theorem secondRRRRRLRChecked : secondRRRRRLR.check smallRowParametersB3T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRRL : SmallRowFastTree := .split secondRRRRRLL secondRRRRRLR

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB3T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRRLLChecked secondRRRRRLRChecked

private def secondRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189), powerIntervalFromScaled (125/128:ℚ) (9505130695527,9507385249722)⟩ ![
    ⟨⟨powerIntervalFromScaled (187068834121/102789888000:ℚ) (35802118816324,36017141326967), powerIntervalFromScaled (751057854043/411159552000:ℚ) (36086287656969,36304364321837)⟩,⟨powerIntervalFromScaled (690191777203249891/500000000000000000:ℚ) (16047974769959,16059328105299), powerIntervalFromScaled (1449129356592604643/1000000000000000000:ℚ) (17234189802491,17248221323314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (35727189718768,35941408695528), powerIntervalFromScaled (75050612461/41115955200:ℚ) (36029846710879,36247315919065)⟩,⟨powerIntervalFromScaled (686445322325449891/500000000000000000:ℚ) (15920320556462,15931393344232), powerIntervalFromScaled (1443424516315404643/1000000000000000000:ℚ) (17134731016379,17148533163061)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99327576107/51394944000:ℚ) (40690994837567,40959986259174), powerIntervalFromScaled (398793518113/205579776000:ℚ) (41015235152824,41287908429264)⟩,⟨powerIntervalFromScaled (934635578265399891/500000000000000000:ℚ) (25039288254114,25073674732189), powerIntervalFromScaled (1947483767335304643/1000000000000000000:ℚ) (26591448740460,26630361426711)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9505130695527,9507385249722), powerIntervalFromScaled (63/64:ℚ) (9668600848526,9670123614207)⟩ ![
    ⟨⟨powerIntervalFromScaled (751057854043/411159552000:ℚ) (36086287656969,36304364321837), powerIntervalFromScaled (376920185801/205579776000:ℚ) (36371648643050,36592802960801)⟩,⟨powerIntervalFromScaled (1390448595846390817/1000000000000000000:ℚ) (16219959617899,16231693330672), powerIntervalFromScaled (1459706212676215737/1000000000000000000:ℚ) (17419072049680,17433532232091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (36029846710879,36247315919065), powerIntervalFromScaled (37673627599/20557977600:ℚ) (36333858515989,36554604650484)⟩,⟨powerIntervalFromScaled (1384804501237390817/1000000000000000000:ℚ) (16123445108214,16134965022329), powerIntervalFromScaled (1455886381644515737/1000000000000000000:ℚ) (17352229370625,17366534232857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (398793518113/205579776000:ℚ) (41015235152824,41287908429264), powerIntervalFromScaled (66712788633/34263296000:ℚ) (41340841039638,41617223925265)⟩,⟨powerIntervalFromScaled (1883343345431890817/1000000000000000000:ℚ) (25316358191827,25351542296221), powerIntervalFromScaled (1962148309122615737/1000000000000000000:ℚ) (26885765443620,26925551950387)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9668600848526,9670123614207), powerIntervalFromScaled (127/128:ℚ) (9833556734942,9834328028497)⟩ ![
    ⟨⟨powerIntervalFromScaled (376920185801/205579776000:ℚ) (36371648643050,36592802960801), powerIntervalFromScaled (756622889161/411159552000:ℚ) (36658202347811,36882457873380)⟩,⟨powerIntervalFromScaled (1400467526859421807/1000000000000000000:ℚ) (16391735305809,16403851661149), powerIntervalFromScaled (735118669125285753/500000000000000000:ℚ) (17603777937939,17618669309697)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (36333858515989,36554604650484), powerIntervalFromScaled (296642737/161239040:ℚ) (36639225829055,36863275652963)⟩,⟨powerIntervalFromScaled (1396688514153321807/1000000000000000000:ℚ) (16326876030690,16338847588876), powerIntervalFromScaled (734159558104435753/500000000000000000:ℚ) (17570087958537,17584900464765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66712788633/34263296000:ℚ) (41340841039638,41617223925265), powerIntervalFromScaled (401759945483/205579776000:ℚ) (41667813157202,41947933471519)⟩,⟨powerIntervalFromScaled (1897386766518221807/1000000000000000000:ℚ) (25593827849189,25629815287474), powerIntervalFromScaled (988392449032235753/500000000000000000:ℚ) (27180547868195,27221214421320)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9833556734942,9834328028497), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (756622889161/411159552000:ℚ) (36658202347811,36882457873380), powerIntervalFromScaled (296642737/160609200:ℚ) (36945949342658,37173329687097)⟩,⟨powerIntervalFromScaled (705220117390437231/500000000000000000:ℚ) (16563289730892,16575790928258), powerIntervalFromScaled (740361304633512801/500000000000000000:ℚ) (17788294821539,17803619841465)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (36639225829055,36863275652963), powerIntervalFromScaled (296642737/160609200:ℚ) (36945949342658,37173329687097)⟩,⟨powerIntervalFromScaled (704271291452637231/500000000000000000:ℚ) (16530601775761,16543029439194), powerIntervalFromScaled (740361304633512801/500000000000000000:ℚ) (17788294821539,17803619841465)⟩⟩,
    ⟨⟨powerIntervalFromScaled (401759945483/205579776000:ℚ) (41667813157202,41947933471519), powerIntervalFromScaled (3150337181/1606092000:ℚ) (41996152162587,42280037790062)⟩,⟨powerIntervalFromScaled (955700657859987231/500000000000000000:ℚ) (25871685427657,25908481843195), powerIntervalFromScaled (995696709781762801/500000000000000000:ℚ) (27475783775868,27517336534715)⟩⟩]))

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB3T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB3T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB3T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB3T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB3T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB3T2Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB3T2Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB3T2Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB3T2Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB3T2Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB3T2Pack4Fast.wy smallRowParametersB3T2Pack4Fast.wz smallRowParametersB3T2Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB3T3Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(313/100:ℚ), (157/50:ℚ)⟩ : RatInterval),⟨![(649651937/803046000:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)],![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)]⟩,(6209415273129/8000000000000:ℚ),(3328911273129/8000000000000:ℚ),(20459/100000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (426687555050,433023365907), powerIntervalFromScaled (12240313/401523000:ℚ) (5700798425,5903300137)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (280853425188003021/500000000000000000:ℚ) (4284583886647,4290008847863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (96806782385,98927592614), powerIntervalFromScaled (559686231/4282912000:ℚ) (128433911523,131074332495)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (264148636523353021/500000000000000000:ℚ) (3915383594829,3920868524613)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (96806782385,98927592614), powerIntervalFromScaled (232871063/1606092000:ℚ) (160427393866,163555471516)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (264148636523353021/500000000000000000:ℚ) (3915383594829,3920868524613)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/401523000:ℚ) (5700798425,5903300137), powerIntervalFromScaled (232871063/803046000:ℚ) (707103064118,715910889143)⟩,⟨powerIntervalFromScaled (89011619216850311/200000000000000000:ℚ) (3043365592275,3048775506592), powerIntervalFromScaled (871269851092812221/1000000000000000000:ℚ) (8166864607819,8169333988123)⟩⟩,
    ⟨⟨powerIntervalFromScaled (559686231/4282912000:ℚ) (128433911523,131074332495), powerIntervalFromScaled (2414697937/6424368000:ℚ) (1231882647928,1243996085812)⟩,⟨powerIntervalFromScaled (78449915283470311/200000000000000000:ℚ) (2527823504407,2533018781987), powerIntervalFromScaled (858996539783012221/1000000000000000000:ℚ) (7998369588243,8001037040260)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/1606092000:ℚ) (160427393866,163555471516), powerIntervalFromScaled (649651937/1606092000:ℚ) (1441411830534,1454517594601)⟩,⟨powerIntervalFromScaled (74239485107690311/200000000000000000:ℚ) (2330996139713,2336069589016), powerIntervalFromScaled (855797191548712221/1000000000000000000:ℚ) (7954631864114,7957349870473)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB3T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (707103064118,715910889143), powerIntervalFromScaled (1139874689/3212184000:ℚ) (1089234350064,1100577834247)⟩,⟨powerIntervalFromScaled (30400102781913313/40000000000000000:ℚ) (6681280267878,6685304046933), powerIntervalFromScaled (864722423211089741/1000000000000000000:ℚ) (8076838118444,8079413979813)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2414697937/6424368000:ℚ) (1231882647928,1243996085812), powerIntervalFromScaled (22467920677/51394944000:ℚ) (1702060203170,1716202350730)⟩,⟨powerIntervalFromScaled (27937604715981313/40000000000000000:ℚ) (5901336603046,5905985056828), powerIntervalFromScaled (812244464830089741/1000000000000000000:ℚ) (7366923813115,7370285513331)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1441411830534,1454517594601), powerIntervalFromScaled (1507694311/3212184000:ℚ) (1981698435752,1996744228306)⟩,⟨powerIntervalFromScaled (26815437205677313/40000000000000000:ℚ) (5556320399837,5561197230725), powerIntervalFromScaled (791291546569489741/1000000000000000000:ℚ) (7089362696326,7093004411497)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066), powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139874689/3212184000:ℚ) (1089234350064,1100577834247), powerIntervalFromScaled (497627963/1284873600:ℚ) (1313454259204,1325972476622)⟩,⟨powerIntervalFromScaled (400619772377090123/500000000000000000:ℚ) (7220718132001,7224229312603), powerIntervalFromScaled (854704735715535819/1000000000000000000:ℚ) (7939714652086,7942449818623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22467920677/51394944000:ℚ) (1702060203170,1716202350730), powerIntervalFromScaled (9617235707/20557977600:ℚ) (1967657591381,1982662656522)⟩,⟨powerIntervalFromScaled (367785263382090123/500000000000000000:ℚ) (6368052408261,6372344331056), powerIntervalFromScaled (793422150404935819/1000000000000000000:ℚ) (7117430755925,7121044881129)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1507694311/3212184000:ℚ) (1981698435752,1996744228306), powerIntervalFromScaled (3223779059/6424368000:ℚ) (2286359927380,2302179864377)⟩,⟨powerIntervalFromScaled (351809402989340123/500000000000000000:ℚ) (5965747590244,5970350020347), powerIntervalFromScaled (765458327146735819/1000000000000000000:ℚ) (6751878646405,6755838926188)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (497627963/1284873600:ℚ) (1313454259204,1325972476622), powerIntervalFromScaled (674132563/1606092000:ℚ) (1560149648676,1573752774491)⟩,⟨powerIntervalFromScaled (402384185117262803/500000000000000000:ℚ) (7267498253648,7270962082456), powerIntervalFromScaled (858110011630627763/1000000000000000000:ℚ) (7986242345440,7988923850575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9617235707/20557977600:ℚ) (1967657591381,1982662656522), powerIntervalFromScaled (4269709643/8565824000:ℚ) (2253857624693,2269604513244)⟩,⟨powerIntervalFromScaled (367591598179612803/500000000000000000:ℚ) (6363125494702,6367421454561), powerIntervalFromScaled (792689678412927763/1000000000000000000:ℚ) (7107777350506,7111400983344)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3223779059/6424368000:ℚ) (2286359927380,2302179864377), powerIntervalFromScaled (429021187/803046000:ℚ) (2614327541993,2630768390649)⟩,⟨powerIntervalFromScaled (349533404309362803/500000000000000000:ℚ) (5909119309626,5913762257901), powerIntervalFromScaled (760819444813027763/1000000000000000000:ℚ) (6691835666787,6695850022314)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB3T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/1606092000:ℚ) (1560149648676,1573752774491), powerIntervalFromScaled (2904920689/6424368000:ℚ) (1829575266921,1844154242154)⟩,⟨powerIntervalFromScaled (401838748626978549/500000000000000000:ℚ) (7253026714939,7256505240244), powerIntervalFromScaled (1713851958021499/2000000000000000:ℚ) (7970054569216,7972754790040)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4269709643/8565824000:ℚ) (2253857624693,2269604513244), powerIntervalFromScaled (3199226641/6046464000:ℚ) (2560844260892,2577197682009)⟩,⟨powerIntervalFromScaled (365186576634228549/500000000000000000:ℚ) (6302042499217,6306388035854), powerIntervalFromScaled (1575110362818099/2000000000000000:ℚ) (7040226371735,7043915986831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/803046000:ℚ) (2614327541993,2630768390649), powerIntervalFromScaled (3640559933/6424368000:ℚ) (2965806674335,2982699218645)⟩,⟨powerIntervalFromScaled (344911499802428549/500000000000000000:ℚ) (5794655961119,5799378328853), powerIntervalFromScaled (1503016379358099/2000000000000000:ℚ) (6571834786066,6575954801244)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076), powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163)⟩ ![
    ⟨⟨powerIntervalFromScaled (2904920689/6424368000:ℚ) (1829575266921,1844154242154), powerIntervalFromScaled (1556655563/3212184000:ℚ) (2121969429476,2137397030746)⟩,⟨powerIntervalFromScaled (199492334521667389/250000000000000000:ℚ) (7177452668597,7181007241103), powerIntervalFromScaled (851155547063939759/1000000000000000000:ℚ) (7891313160449,7894103717958)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3199226641/6046464000:ℚ) (2560844260892,2577197682009), powerIntervalFromScaled (28768595039/51394944000:ℚ) (2888791963918,2905603063505)⟩,⟨powerIntervalFromScaled (180287183702692389/250000000000000000:ℚ) (6185429253935,6189866977546), powerIntervalFromScaled (778028647666839759/1000000000000000000:ℚ) (6915439850801,6919248805177)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3640559933/6424368000:ℚ) (2965806674335,2982699218645), powerIntervalFromScaled (384895037/642436800:ℚ) (3340992248687,3358151994787)⟩,⟨powerIntervalFromScaled (168973460420642389/250000000000000000:ℚ) (5623532840116,5628367627742), powerIntervalFromScaled (737532406322539759/1000000000000000000:ℚ) (6393026579267,6397297951101)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (1556655563/3212184000:ℚ) (2121969429476,2137397030746), powerIntervalFromScaled (882523/1606092:ℚ) (2776546898165,2793222021536)⟩,⟨powerIntervalFromScaled (753696076108410653/1000000000000000000:ℚ) (6599969271410,6604064805572), powerIntervalFromScaled (857445847411134721/1000000000000000000:ℚ) (7977160778222,7979852789150)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28768595039/51394944000:ℚ) (2888791963918,2905603063505), powerIntervalFromScaled (1595946611/2569747200:ℚ) (3608226806647,3625455252051)⟩,⟨powerIntervalFromScaled (670472753056910653/1000000000000000000:ℚ) (5557377885991,5562254064746), powerIntervalFromScaled (780763593966934721/1000000000000000000:ℚ) (6951191473169,6954966577206)⟩⟩,
    ⟨⟨powerIntervalFromScaled (384895037/642436800:ℚ) (3340992248687,3358151994787), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4163216446857,4180299130422)⟩,⟨powerIntervalFromScaled (614988365219810653/1000000000000000000:ℚ) (4894894977602,4900118381794), powerIntervalFromScaled (735543565490034721/1000000000000000000:ℚ) (6367709416475,6372001620499)⟩⟩])

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB3T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB3T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/1606092:ℚ) (2776546898165,2793222021536), powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575)⟩,⟨powerIntervalFromScaled (108041176162773941/250000000000000000:ℚ) (2914691708736,2920061214077), powerIntervalFromScaled (425017655091862769/500000000000000000:ℚ) (7876055753966,7878863680504)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1595946611/2569747200:ℚ) (3608226806647,3625455252051), powerIntervalFromScaled (927505853/1070728000:ℚ) (7354349213647,7364917274613)⟩,⟨powerIntervalFromScaled (83085188511823941/250000000000000000:ℚ) (1981412793624,1986207126951), powerIntervalFromScaled (383433659667762769/500000000000000000:ℚ) (6770149715070,6774093381234)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4163216446857,4180299130422), powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978)⟩,⟨powerIntervalFromScaled (56193304952698941/250000000000000000:ℚ) (1115319493766,1118977791531), powerIntervalFromScaled (355684177657262769/500000000000000000:ℚ) (6062550369353,6067081682998)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB3T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB3T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB3T3Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575), powerIntervalFromScaled (429021187/401523000:ℚ) (11515333117445,11522963572406)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (137806972607726059/250000000000000000:ℚ) (4167642176696,4173091475015)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7354349213647,7364917274613), powerIntervalFromScaled (14280407417/12848736000:ℚ) (12523473731058,12536710901065)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (112778149281676059/250000000000000000:ℚ) (3104398191604,3109824410288)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14303803284830,14327860622964)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85789949885651059/250000000000000000:ℚ) (2076919196861,2081798306942)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (429021187/401523000:ℚ) (11515333117445,11522963572406), powerIntervalFromScaled (1066432811/803046000:ℚ) (18297900031217,18349878005183)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649250590877034721/1000000000000000000:ℚ) (5300819741628,5305845196395)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14280407417/12848736000:ℚ) (12523473731058,12536710901065), powerIntervalFromScaled (8715372299/6424368000:ℚ) (19148302803513,19206792386901)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (734942029048834721/1000000000000000000:ℚ) (6360058417944,6364356888062)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14303803284830,14327860622964), powerIntervalFromScaled (2316775433/1606092000:ℚ) (21822866631437,21902966237919)⟩,⟨powerIntervalFromScaled (1802427258221313/40000000000000000:ℚ) (105142408720,105859852814), powerIntervalFromScaled (1004559414150634721/1000000000000000000:ℚ) (10066971024789,10067071492955)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB3T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18297900031217,18349878005183), powerIntervalFromScaled (2341256059/1606092000:ℚ) (22316968235669,22401235939030)⟩,⟨powerIntervalFromScaled (71926331995201073/250000000000000000:ℚ) (1602997467951,1607384672265), powerIntervalFromScaled (856583524838312221/1000000000000000000:ℚ) (7965374584490,7968080207001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8715372299/6424368000:ℚ) (19148302803513,19206792386901), powerIntervalFromScaled (38011826377/25697472000:ℚ) (23022917347380,23113229826730)⟩,⟨powerIntervalFromScaled (93186401302601073/250000000000000000:ℚ) (2345296512889,2350379625734), powerIntervalFromScaled (927782913608312221/1000000000000000000:ℚ) (8957008282897,8958481342838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (21822866631437,21902966237919), powerIntervalFromScaled (252516587/160609200:ℚ) (26217212717911,26336115168938)⟩,⟨powerIntervalFromScaled (160050497000701073/250000000000000000:ℚ) (5192614014552,5197696923010), powerIntervalFromScaled (1250071447829112221/1000000000000000000:ℚ) (13874951958464,13881747749461)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561)⟩ ![
    ⟨⟨powerIntervalFromScaled (2341256059/1606092000:ℚ) (22316968235669,22401235939030), powerIntervalFromScaled (978180511/642436800:ℚ) (24485766780449,24588927962184)⟩,⟨powerIntervalFromScaled (596337892673705591/1000000000000000000:ℚ) (4678318444802,4683627159896), powerIntervalFromScaled (57421951324557899/62500000000000000:ℚ) (8829171686361,8830813239322)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38011826377/25697472000:ℚ) (23022917347380,23113229826730), powerIntervalFromScaled (15834797987/10278988800:ℚ) (25102694814705,25211400268885)⟩,⟨powerIntervalFromScaled (666932803844805591/1000000000000000000:ℚ) (5514314173806,5519216665703), powerIntervalFromScaled (61312403241439149/62500000000000000:ℚ) (9722025057741,9722434243647)⟩⟩,
    ⟨⟨powerIntervalFromScaled (252516587/160609200:ℚ) (26217212717911,26336115168938), powerIntervalFromScaled (5258722177/3212184000:ℚ) (28575247528933,28716453234347)⟩,⟨powerIntervalFromScaled (986362340897905591/1000000000000000000:ℚ) (9800239952105,9800535187250), powerIntervalFromScaled (83218984275576649/62500000000000000:ℚ) (15221109684698,15230673347417)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (978180511/642436800:ℚ) (24485766780449,24588927962184), powerIntervalFromScaled (79676453/50190375:ℚ) (26761555001310,26885519979533)⟩,⟨powerIntervalFromScaled (141969172608690311/200000000000000000:ℚ) (6043493027660,6048038525304), powerIntervalFromScaled (1055091710022608923/1000000000000000000:ℚ) (10818660359776,10819933261181)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15834797987/10278988800:ℚ) (25102694814705,25211400268885), powerIntervalFromScaled (6860360593/4282912000:ℚ) (27278130200269,27406948005969)⟩,⟨powerIntervalFromScaled (154307733293810311/200000000000000000:ℚ) (6830837993120,6834725949540), powerIntervalFromScaled (1107234512666208923/1000000000000000000:ℚ) (11612141821826,11614737163286)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5258722177/3212184000:ℚ) (28575247528933,28716453234347), powerIntervalFromScaled (2733556307/1606092000:ℚ) (31041285567653,31206802700779)⟩,⟨powerIntervalFromScaled (223758787578370311/200000000000000000:ℚ) (11790453971167,11793357872573), powerIntervalFromScaled (1487219982147208923/1000000000000000000:ℚ) (17902940833952,17918536739553)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB3T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776)⟩ ![
    ⟨⟨powerIntervalFromScaled (79676453/50190375:ℚ) (26761555001310,26885519979533), powerIntervalFromScaled (10406976421/6424368000:ℚ) (27939752948110,28074853792623)⟩,⟨powerIntervalFromScaled (110239483338446907/125000000000000000:ℚ) (8313925005304,8316217270523), powerIntervalFromScaled (535254946523803021/500000000000000000:ℚ) (11051420608125,11053072676057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6860360593/4282912000:ℚ) (27278130200269,27406948005969), powerIntervalFromScaled (167798991413/102789888000:ℚ) (28401872298542,28541405771177)⟩,⟨powerIntervalFromScaled (116696673325434407/125000000000000000:ℚ) (9039276197113,9040639384048), powerIntervalFromScaled (558582545451503021/500000000000000000:ℚ) (11765275532676,11768135617780)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2733556307/1606092000:ℚ) (31041285567653,31206802700779), powerIntervalFromScaled (2228523133/1284873600:ℚ) (32314977493459,32493420078093)⟩,⟨powerIntervalFromScaled (163736115417734407/125000000000000000:ℚ) (14859935766566,14868738613921), powerIntervalFromScaled (756183260797303021/500000000000000000:ℚ) (18348854207440,18365514116386)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776), powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576)⟩ ![
    ⟨⟨powerIntervalFromScaled (10406976421/6424368000:ℚ) (27939752948110,28074853792623), powerIntervalFromScaled (5307683429/3212184000:ℚ) (29144914961860,29291650152525)⟩,⟨powerIntervalFromScaled (3678359267130551/3906250000000000:ℚ) (9154567340498,9155774674068), powerIntervalFromScaled (11365687974708551/10000000000000000:ℚ) (12066325641553,12069714861623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167798991413/102789888000:ℚ) (28401872298542,28541405771177), powerIntervalFromScaled (85474664297/51394944000:ℚ) (29549710064223,29700406546942)⟩,⟨powerIntervalFromScaled (3858874638393051/3906250000000000:ℚ) (9822288153767,9822551098577), powerIntervalFromScaled (11774444369125551/10000000000000000:ℚ) (12708378819599,12712933774184)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2228523133/1284873600:ℚ) (32314977493459,32493420078093), powerIntervalFromScaled (5675503051/3212184000:ℚ) (33615873981502,33807763875212)⟩,⟨powerIntervalFromScaled (43099450841260033/31250000000000000:ℚ) (16027489715633,16038797927852), powerIntervalFromScaled (15881801697395551/10000000000000000:ℚ) (19714154954078,19734172014760)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576), powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688)⟩ ![
    ⟨⟨powerIntervalFromScaled (5307683429/3212184000:ℚ) (29144914961860,29291650152525), powerIntervalFromScaled (2164751459/1284873600:ℚ) (30377110633744,30535985396595)⟩,⟨powerIntervalFromScaled (62595030633441433/62500000000000000:ℚ) (10022317919030,10022351325394), powerIntervalFromScaled (1202786263652688921/1000000000000000000:ℚ) (13111721090159,13117033381063)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85474664297/51394944000:ℚ) (29549710064223,29700406546942), powerIntervalFromScaled (2321328877/1370531840:ℚ) (30721701835336,30884014331119)⟩,⟨powerIntervalFromScaled (65125000023210183/62500000000000000:ℚ) (10622264724909,10623223525185), powerIntervalFromScaled (1237589157105088921/1000000000000000000:ℚ) (13672141373435,13678536676699)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5675503051/3212184000:ℚ) (33615873981502,33807763875212), powerIntervalFromScaled (11559396539/6424368000:ℚ) (34944040644909,35149906114517)⟩,⟨powerIntervalFromScaled (90538524506203933/62500000000000000:ℚ) (17225239226703,17239250070206), powerIntervalFromScaled (1664178335444888921/1000000000000000000:ℚ) (21113697080679,21137302630260)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688), powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105)⟩ ![
    ⟨⟨powerIntervalFromScaled (2164751459/1284873600:ℚ) (30377110633744,30535985396595), powerIntervalFromScaled (2758036933/1606092000:ℚ) (31636408376242,31807934583958)⟩,⟨powerIntervalFromScaled (212298337452609451/200000000000000000:ℚ) (10915085878776,10916514956608), powerIntervalFromScaled (1269155504468567079/1000000000000000000:ℚ) (14186859155990,14194279511753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2321328877/1370531840:ℚ) (30721701835336,30884014331119), powerIntervalFromScaled (44312500739/25697472000:ℚ) (31917905021870,32092292115105)⟩,⟨powerIntervalFromScaled (219190161484449451/200000000000000000:ℚ) (11438919788581,11441219304892), powerIntervalFromScaled (1297591257583267079/1000000000000000000:ℚ) (14655684038927,14664062430818)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11559396539/6424368000:ℚ) (34944040644909,35149906114517), powerIntervalFromScaled (367743343/200761500:ℚ) (36299542056958,36519917689985)⟩,⟨powerIntervalFromScaled (303636937675909451/200000000000000000:ℚ) (18452522001862,18469431616226), powerIntervalFromScaled (1740353815071267079/1000000000000000000:ℚ) (22546804684503,22574228930703)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB3T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105), powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450)⟩ ![
    ⟨⟨powerIntervalFromScaled (2758036933/1606092000:ℚ) (31636408376242,31807934583958), powerIntervalFromScaled (11240538169/6424368000:ℚ) (32922875465228,33107571540923)⟩,⟨powerIntervalFromScaled (22431362318906879/20000000000000000:ℚ) (11833376179070,11836354960602), powerIntervalFromScaled (1335670074919823051/1000000000000000000:ℚ) (15291043997639,15300756470970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44312500739/25697472000:ℚ) (31917905021870,32092292115105), powerIntervalFromScaled (180400340137/102789888000:ℚ) (33138376136944,33325301917457)⟩,⟨powerIntervalFromScaled (22994355610162879/20000000000000000:ℚ) (12271705235157,12275461909852), powerIntervalFromScaled (1357443112573223051/1000000000000000000:ℚ) (15658173303194,15668674788650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (367743343/200761500:ℚ) (36299542056958,36519917689985), powerIntervalFromScaled (11976177413/6424368000:ℚ) (37682441785874,37917868404743)⟩,⟨powerIntervalFromScaled (31757629680338879/20000000000000000:ℚ) (19708715069932,19728718466458), powerIntervalFromScaled (1816699761301823051/1000000000000000000:ℚ) (24012839266357,24044311283590)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450), powerIntervalFromScaled (59/64:ℚ) (8402299551891,8409137236896)⟩ ![
    ⟨⟨powerIntervalFromScaled (11240538169/6424368000:ℚ) (32922875465228,33107571540923), powerIntervalFromScaled (907578671/513949440:ℚ) (33576318237421,33767795677253)⟩,⟨powerIntervalFromScaled (38009610920477343/31250000000000000:ℚ) (13328562413906,13334289576837), powerIntervalFromScaled (1335606522170233171/1000000000000000000:ℚ) (15289976459662,15299686657812)⟩⟩,
    ⟨⟨powerIntervalFromScaled (180400340137/102789888000:ℚ) (33138376136944,33325301917457), powerIntervalFromScaled (72790203491/41115955200:ℚ) (33757729590107,33951100448197)⟩,⟨powerIntervalFromScaled (38683050519589843/31250000000000000:ℚ) (13676493251731,13682897101518), powerIntervalFromScaled (1353936999264633171/1000000000000000000:ℚ) (15598867254064,15609240401034)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11976177413/6424368000:ℚ) (37682441785874,37917868404743), powerIntervalFromScaled (24160745263/12848736000:ℚ) (38384185617570,38627342463367)⟩,⟨powerIntervalFromScaled (52883255672496093/31250000000000000:ℚ) (21638591375715,21663579152769), powerIntervalFromScaled (1821561200781633171/1000000000000000000:ℚ) (24107182863739,24138920052964)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8402299551891,8409137236896), powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072)⟩ ![
    ⟨⟨powerIntervalFromScaled (907578671/513949440:ℚ) (33576318237421,33767795677253), powerIntervalFromScaled (5724464303/3212184000:ℚ) (34236578079803,34434968903959)⟩,⟨powerIntervalFromScaled (38971527129528301/31250000000000000:ℚ) (13826404968198,13833104487241), powerIntervalFromScaled (1368287972228703821/1000000000000000000:ℚ) (15842067504774,15852969072153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72790203491/41115955200:ℚ) (33757729590107,33951100448197), powerIntervalFromScaled (30591779553/17131648000:ℚ) (34383170826394,34583104815814)⟩,⟨powerIntervalFromScaled (39538437606672051/31250000000000000:ℚ) (14122521052133,14129811728360), powerIntervalFromScaled (1383101563414203821/1000000000000000000:ℚ) (16094360767995,16105816424080)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24160745263/12848736000:ℚ) (38384185617570,38627342463367), powerIntervalFromScaled (243691357/128487360:ℚ) (39092802427857,39343827006734)⟩,⟨powerIntervalFromScaled (26998056346246963/15625000000000000:ℚ) (22310002064884,22336785662021), powerIntervalFromScaled (1859173782506203821/1000000000000000000:ℚ) (24841078511112,24874897202646)⟩⟩]))

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB3T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072), powerIntervalFromScaled (61/64:ℚ) (9023618014760,9027951223400)⟩ ![
    ⟨⟨powerIntervalFromScaled (5724464303/3212184000:ℚ) (34236578079803,34434968903959), powerIntervalFromScaled (23106247649/12848736000:ℚ) (34903663099580,35109100121366)⟩,⟨powerIntervalFromScaled (6389473882343527/5000000000000000:ℚ) (14330427884763,14338139190055), powerIntervalFromScaled (1401001170656335229/1000000000000000000:ℚ) (16400900842289,16413037690572)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30591779553/17131648000:ℚ) (34383170826394,34583104815814), powerIntervalFromScaled (370251691817/205579776000:ℚ) (35014706670632,35221322512973)⟩,⟨powerIntervalFromScaled (6462770255639027/5000000000000000:ℚ) (14572281465369,14580487761372), powerIntervalFromScaled (1412223409817035229/1000000000000000000:ℚ) (16594024503133,16606594928786)⟩⟩,
    ⟨⟨powerIntervalFromScaled (243691357/128487360:ℚ) (39092802427857,39343827006734), powerIntervalFromScaled (24577526137/12848736000:ℚ) (39808299894534,40067330469026)⟩,⟨powerIntervalFromScaled (8817586056370527/5000000000000000:ℚ) (22988487838359,23017116953895), powerIntervalFromScaled (1896824205422335229/1000000000000000000:ℚ) (25582694268548,25618649385546)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9023618014760,9027951223400), powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189)⟩ ![
    ⟨⟨powerIntervalFromScaled (23106247649/12848736000:ℚ) (34903663099580,35109100121366), powerIntervalFromScaled (11657319043/6424368000:ℚ) (35577581340019,35790198160408)⟩,⟨powerIntervalFromScaled (1308724671553013659/1000000000000000000:ℚ) (14840560171986,14849322573426), powerIntervalFromScaled (35843635903358239/25000000000000000:ℚ) (16966404938782,16979820861802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (370251691817/205579776000:ℚ) (35014706670632,35221322512973), powerIntervalFromScaled (186701014499/102789888000:ℚ) (35652343896885,35865760977242)⟩,⟨powerIntervalFromScaled (1319829028658213659/1000000000000000000:ℚ) (15025687324709,15034837714897), powerIntervalFromScaled (36032542945443239/25000000000000000:ℚ) (17097768752283,17111485875982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24577526137/12848736000:ℚ) (39808299894534,40067330469026), powerIntervalFromScaled (12392958287/6424368000:ℚ) (40530685638487,40797861222625)⟩,⟨powerIntervalFromScaled (1799188351048413659/1000000000000000000:ℚ) (23673982255356,23704506444151), powerIntervalFromScaled (48362793558900739/25000000000000000:ℚ) (26331962348897,26370108675480)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189), powerIntervalFromScaled (63/64:ℚ) (9668600848526,9670123614207)⟩ ![
    ⟨⟨powerIntervalFromScaled (11657319043/6424368000:ℚ) (35577581340019,35790198160408), powerIntervalFromScaled (23523028523/12848736000:ℚ) (36258340781518,36478271783785)⟩,⟨powerIntervalFromScaled (1339577964151390817/1000000000000000000:ℚ) (15356733003362,15366585690407), powerIntervalFromScaled (1466520102787404643/1000000000000000000:ℚ) (17538510338691,17553249012148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (186701014499/102789888000:ℚ) (35652343896885,35865760977242), powerIntervalFromScaled (7383379729/4030976000:ℚ) (36296089229253,36516427591963)⟩,⟨powerIntervalFromScaled (1347054219837990817/1000000000000000000:ℚ) (15482653446733,15492776087527), powerIntervalFromScaled (1470335683605204643/1000000000000000000:ℚ) (17605505743814,17620401162833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12392958287/6424368000:ℚ) (40530685638487,40797861222625), powerIntervalFromScaled (24994307011/12848736000:ℚ) (41259967224591,41535427579081)⟩,⟨powerIntervalFromScaled (1834888393998190817/1000000000000000000:ℚ) (24366420507584,24398889181329), powerIntervalFromScaled (1972235682317004643/1000000000000000000:ℚ) (27088816573015,27129208754345)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9668600848526,9670123614207), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (23523028523/12848736000:ℚ) (36258340781518,36478271783785), powerIntervalFromScaled (296642737/160609200:ℚ) (36945949342658,37173329687097)⟩,⟨powerIntervalFromScaled (685227039075787231/500000000000000000:ℚ) (15878879594837,15889861636373), powerIntervalFromScaled (749662259811135753/500000000000000000:ℚ) (18117149550999,18133254532219)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7383379729/4030976000:ℚ) (36296089229253,36516427591963), powerIntervalFromScaled (296642737/160609200:ℚ) (36945949342658,37173329687097)⟩,⟨powerIntervalFromScaled (687114461462537231/500000000000000000:ℚ) (15943096535208,15954219266024), powerIntervalFromScaled (749662259811135753/500000000000000000:ℚ) (18117149550999,18133254532219)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24994307011/12848736000:ℚ) (41259967224591,41535427579081), powerIntervalFromScaled (3150337181/1606092000:ℚ) (41996152162587,42280037790062)⟩,⟨powerIntervalFromScaled (935308361229437231/500000000000000000:ℚ) (25065739343188,25100201770713), powerIntervalFromScaled (1004997664959385753/500000000000000000:ℚ) (27853192296755,27895884839137)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB3T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB3T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB3T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB3T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB3T3Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB3T3Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (426687555050,433023365907), powerIntervalFromScaled (461763727/1070728000:ℚ) (1653274630304,1667237979632)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (237867879140153021/500000000000000000:ℚ) (3356559412361,3362034373127)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (96806782385,98927592614), powerIntervalFromScaled (4253796047/12848736000:ℚ) (938903138929,949339668528)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (254361917773403021/500000000000000000:ℚ) (3704079070920,3709575228546)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (96806782385,98927592614), powerIntervalFromScaled (739617643/2141456000:ℚ) (1027916763624,1038902921797)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (254361917773403021/500000000000000000:ℚ) (3704079070920,3709575228546)⟩⟩]

private theorem secondLLLChecked : secondLLL.check smallRowParametersB3T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) false)=true :=
  by decide +kernel

private def secondLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (461763727/1070728000:ℚ) (1653274630304,1667237979632), powerIntervalFromScaled (3420234299/6424368000:ℚ) (2594910946331,2611320652934)⟩,⟨powerIntervalFromScaled (51103423941030311/200000000000000000:ℚ) (1346521933538,1350558693345), powerIntervalFromScaled (34369435121507899/62500000000000000:ℚ) (4153018976151,4158470976008)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4253796047/12848736000:ℚ) (938903138929,949339668528), powerIntervalFromScaled (11290109653/25697472000:ℚ) (1720317483296,1734524846866)⟩,⟨powerIntervalFromScaled (68639340062390311/200000000000000000:ℚ) (2077247393638,2082126783554), powerIntervalFromScaled (38834256942601649/62500000000000000:ℚ) (4969459465674,4974650156356)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/2141456000:ℚ) (1027916763624,1038902921797), powerIntervalFromScaled (5920919543/12848736000:ℚ) (1905248082231,1920066390355)⟩,⟨powerIntervalFromScaled (64928509192610311/200000000000000000:ℚ) (1914336659526,1919067358579), powerIntervalFromScaled (38277921788257899/62500000000000000:ℚ) (4865196826430,4870432789456)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352)⟩ ![
    ⟨⟨powerIntervalFromScaled (3420234299/6424368000:ℚ) (2594910946331,2611320652934), powerIntervalFromScaled (499341369/856582400:ℚ) (3150973695664,3168024223767)⟩,⟨powerIntervalFromScaled (99123225620601073/250000000000000000:ℚ) (2568109561643,2573326891423), powerIntervalFromScaled (269502442994657383/500000000000000000:ℚ) (4032551161574,4038022467187)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11290109653/25697472000:ℚ) (1720317483296,1734524846866), powerIntervalFromScaled (5072547373/10278988800:ℚ) (2206023010804,2221658389640)⟩,⟨powerIntervalFromScaled (122782371473776073/250000000000000000:ℚ) (3517366385989,3522857514461), powerIntervalFromScaled (313232116146407383/500000000000000000:ℚ) (5029703927016,5034866966179)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5920919543/12848736000:ℚ) (1905248082231,1920066390355), powerIntervalFromScaled (4441684257/8565824000:ℚ) (2452596291655,2468756644854)⟩,⟨powerIntervalFromScaled (116604915093426073/250000000000000000:ℚ) (3260416042214,3265875875678), powerIntervalFromScaled (303985586199657383/500000000000000000:ℚ) (4813041440035,4818298802918)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352), powerIntervalFromScaled (17/32:ℚ) (2583091189694,2599481606079)⟩ ![
    ⟨⟨powerIntervalFromScaled (499341369/856582400:ℚ) (3150973695664,3168024223767), powerIntervalFromScaled (919405471/1511616000:ℚ) (3450645873964,3467845461288)⟩,⟨powerIntervalFromScaled (28113244424353707/62500000000000000:ℚ) (3091253948366,3096676808286), powerIntervalFromScaled (260650010031498657/500000000000000000:ℚ) (3839415246277,3844906222120)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5072547373/10278988800:ℚ) (2206023010804,2221658389640), powerIntervalFromScaled (53507991289/102789888000:ℚ) (2473102208991,2489300823681)⟩,⟨powerIntervalFromScaled (34229148409397457/62500000000000000:ℚ) (4128132914584,4133589335130), powerIntervalFromScaled (307897544274498657/500000000000000000:ℚ) (4904333402154,4909552758614)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4441684257/8565824000:ℚ) (2452596291655,2468756644854), powerIntervalFromScaled (1654901131/3023232000:ℚ) (2753995553281,2770640823230)⟩,⟨powerIntervalFromScaled (32470773412216207/62500000000000000:ℚ) (3820299502093,3825791647660), powerIntervalFromScaled (295568880231948657/500000000000000000:ℚ) (4618493099448,4623822771403)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2583091189694,2599481606079), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (919405471/1511616000:ℚ) (3450645873964,3467845461288), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3764861284897,3782086529922)⟩,⟨powerIntervalFromScaled (456340405771877249/1000000000000000000:ℚ) (3157407765061,3162846689488), powerIntervalFromScaled (526775343538912221/1000000000000000000:ℚ) (3898819745208,3904306182323)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53507991289/102789888000:ℚ) (2473102208991,2489300823681), powerIntervalFromScaled (3518156803/6424368000:ℚ) (2756496420501,2773145043561)⟩,⟨powerIntervalFromScaled (557234554407977249/1000000000000000000:ℚ) (4234548116070,4239984081199), powerIntervalFromScaled (624529710036212221/1000000000000000000:ℚ) (5006896856433,5012070491143)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1654901131/3023232000:ℚ) (2753995553281,2770640823230), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3074068724043,3091059993156)⟩,⟨powerIntervalFromScaled (525443059448477249/1000000000000000000:ℚ) (3884338321384,3889825990272), powerIntervalFromScaled (596440375607212221/1000000000000000000:ℚ) (4679499937863,4684808227534)⟩⟩])))

private theorem secondLLRChecked : secondLLR.check smallRowParametersB3T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) true)=true :=
  by decide +kernel

private def secondLL : SmallRowFastTree := .split secondLLL secondLLR

private theorem secondLLChecked : secondLL.check smallRowParametersB3T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  SmallRowFastTree.check_split secondLLLChecked secondLLRChecked

private def secondLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (15/32:ℚ) (1976124673794,1991154354867)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3764861284897,3782086529922), powerIntervalFromScaled (5643065627/8565824000:ℚ) (4093703101553,4110823991100)⟩,⟨powerIntervalFromScaled (18359118154501313/40000000000000000:ℚ) (3184260906653,3189705758898), powerIntervalFromScaled (264179134085612207/500000000000000000:ℚ) (3916047899910,3921532767057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3518156803/6424368000:ℚ) (2756496420501,2773145043561), powerIntervalFromScaled (59073026407/102789888000:ℚ) (3056321892614,3073298217296)⟩,⟨powerIntervalFromScaled (22509221249717313/40000000000000000:ℚ) (4296063147997,4301485461312), powerIntervalFromScaled (314597377305412207/500000000000000000:ℚ) (5061951748861,5067099543353)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3074068724043,3091059993156), powerIntervalFromScaled (10366582199/17131648000:ℚ) (3412950659746,3430138414907)⟩,⟨powerIntervalFromScaled (21081860459273313/40000000000000000:ℚ) (3901769346195,3907255522567), powerIntervalFromScaled (298718762128312207/500000000000000000:ℚ) (4691000720752,4696304846068)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1976124673794,1991154354867), powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066)⟩ ![
    ⟨⟨powerIntervalFromScaled (5643065627/8565824000:ℚ) (4093703101553,4110823991100), powerIntervalFromScaled (8789424409/12848736000:ℚ) (4437251688599,4454131791531)⟩,⟨powerIntervalFromScaled (457736335402903277/1000000000000000000:ℚ) (3171610813914,3177052915961), powerIntervalFromScaled (526062419467589741/1000000000000000000:ℚ) (3891068388857,3896555495300)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59073026407/102789888000:ℚ) (3056321892614,3073298217296), powerIntervalFromScaled (30927771983/51394944000:ℚ) (3372690028028,3389862995848)⟩,⟨powerIntervalFromScaled (564163214971203277/1000000000000000000:ℚ) (4312145316130,4317563842830), powerIntervalFromScaled (629800540361489741/1000000000000000000:ℚ) (5069115076603,5074259443059)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10366582199/17131648000:ℚ) (3412950659746,3430138414907), powerIntervalFromScaled (16291480141/25697472000:ℚ) (3770770523676,3787995043785)⟩,⟨powerIntervalFromScaled (524350010177503277/1000000000000000000:ℚ) (3872470154130,3877958772432), powerIntervalFromScaled (594137663648289741/1000000000000000000:ℚ) (4652975711806,4658293444717)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066), powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626)⟩ ![
    ⟨⟨powerIntervalFromScaled (8789424409/12848736000:ℚ) (4437251688599,4454131791531), powerIntervalFromScaled (3645700151/5139494400:ℚ) (4795584799706,4812081447958)⟩,⟨powerIntervalFromScaled (226314323810290123/500000000000000000:ℚ) (3119741292529,3125171326752), powerIntervalFromScaled (519903001862035819/1000000000000000000:ℚ) (3824305028593,3829796940856)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30927771983/51394944000:ℚ) (3372690028028,3389862995848), powerIntervalFromScaled (2585522461/4111595520:ℚ) (3705707801567,3722937903656)⟩,⟨powerIntervalFromScaled (280771501025390123/500000000000000000:ℚ) (4282747450086,4288172830653), powerIntervalFromScaled (626359167919135819/1000000000000000000:ℚ) (5028464419249,5033628038225)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16291480141/25697472000:ℚ) (3770770523676,3787995043785), powerIntervalFromScaled (34066173967/51394944000:ℚ) (4147652282264,4164743994427)⟩,⟨powerIntervalFromScaled (258681196486840123/500000000000000000:ℚ) (3796874520977,3802367905179), powerIntervalFromScaled (586551118354335819/1000000000000000000:ℚ) (4565930314750,4571277445492)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (3645700151/5139494400:ℚ) (4795584799706,4812081447958), powerIntervalFromScaled (1573179391/2141456000:ℚ) (5168777754393,5184742212606)⟩,⟨powerIntervalFromScaled (221834713211512803/500000000000000000:ℚ) (3029421741879,3034827676020), powerIntervalFromScaled (509896957580427763/1000000000000000000:ℚ) (3716637664905,3722133648351)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2585522461/4111595520:ℚ) (3705707801567,3722937903656), powerIntervalFromScaled (16855144771/25697472000:ℚ) (4055478124189,4072617679623)⟩,⟨powerIntervalFromScaled (277440939860662803/500000000000000000:ℚ) (4208302021777,4213743406770), powerIntervalFromScaled (618884657394327763/1000000000000000000:ℚ) (4940534114167,4945737694802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34066173967/51394944000:ℚ) (4147652282264,4164743994427), powerIntervalFromScaled (2962448971/4282912000:ℚ) (4543715137330,4560494945489)⟩,⟨powerIntervalFromScaled (253047076567362803/500000000000000000:ℚ) (3675976994334,3681473311126), powerIntervalFromScaled (574690209324627763/1000000000000000000:ℚ) (4430899704293,4436287520254)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB3T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076)⟩ ![
    ⟨⟨powerIntervalFromScaled (1573179391/2141456000:ℚ) (5168777754393,5184742212606), powerIntervalFromScaled (19527804629/25697472000:ℚ) (5556903597109,5572181221936)⟩,⟨powerIntervalFromScaled (215437399637878549/500000000000000000:ℚ) (2901916695374,2907281731892), powerIntervalFromScaled (992126336878099/2000000000000000:ℚ) (3569411341307,3574905326364)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16855144771/25697472000:ℚ) (4055478124189,4072617679623), powerIntervalFromScaled (70203096643/102789888000:ℚ) (4422100162908,4438993576665)⟩,⟨powerIntervalFromScaled (272096781901428549/500000000000000000:ℚ) (4089723668799,4095186472238), powerIntervalFromScaled (1214786262918899/2000000000000000:ℚ) (4806318441897,4811578502116)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2962448971/4282912000:ℚ) (4543715137330,4560494945489), powerIntervalFromScaled (37032601337/51394944000:ℚ) (4959073905387,4975353494616)⟩,⟨powerIntervalFromScaled (245278786003878549/500000000000000000:ℚ) (3511349133711,3516839858086), powerIntervalFromScaled (1117138860290699/2000000000000000:ℚ) (4249462957900,4254895734794)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076), powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163)⟩ ![
    ⟨⟨powerIntervalFromScaled (19527804629/25697472000:ℚ) (5556903597109,5572181221936), powerIntervalFromScaled (10088728283/12848736000:ℚ) (5960033240853,5974463630914)⟩,⟨powerIntervalFromScaled (103565669517467389/250000000000000000:ℚ) (2739006666965,2744307220229), powerIntervalFromScaled (478422714045139759/1000000000000000000:ℚ) (3384454558191,3389933133107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70203096643/102789888000:ℚ) (4422100162908,4438993576665), powerIntervalFromScaled (36492807101/51394944000:ℚ) (4805669623544,4822153626338)⟩,⟨powerIntervalFromScaled (132373419631867389/250000000000000000:ℚ) (3928420358598,3933904028434), powerIntervalFromScaled (591903057465239759/1000000000000000000:ℚ) (4627282075377,4632608740665)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37032601337/51394944000:ℚ) (4959073905387,4975353494616), powerIntervalFromScaled (19257907511/25697472000:ℚ) (5393839352397,5409421471574)⟩,⟨powerIntervalFromScaled (117691723500967389/250000000000000000:ℚ) (3305168973193,3310636367308), powerIntervalFromScaled (538205683217339759/1000000000000000000:ℚ) (4023767862457,4029240367448)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (10088728283/12848736000:ℚ) (5960033240853,5974463630914), powerIntervalFromScaled (536919011/642436800:ℚ) (6811577695200,6823810078780)⟩,⟨powerIntervalFromScaled (350637270384010653/1000000000000000000:ℚ) (2143761280751,2148695800904), powerIntervalFromScaled (473639466273434721/1000000000000000000:ℚ) (3334847641344,3340319549676)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36492807101/51394944000:ℚ) (4805669623544,4822153626338), powerIntervalFromScaled (1963766233/2569747200:ℚ) (5624017808010,5639163587646)⟩,⟨powerIntervalFromScaled (469101919497410653/1000000000000000000:ℚ) (3288005738523,3293470340684), powerIntervalFromScaled (589075828004334721/1000000000000000000:ℚ) (4594839632666,4600177272242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19257907511/25697472000:ℚ) (5393839352397,5409421471574), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6322014844141,6335575824678)⟩,⟨powerIntervalFromScaled (399460695794210653/1000000000000000000:ℚ) (2596406400799,2601638654701), powerIntervalFromScaled (530258855119034721/1000000000000000000:ℚ) (3936765445147,3942248274551)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB3T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB3T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (536919011/642436800:ℚ) (6811577695200,6823810078780), powerIntervalFromScaled (519/500:ℚ) (10826806200267,10830844895689)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (223266115240112769/500000000000000000:ℚ) (3058189973601,3063604014813)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1963766233/2569747200:ℚ) (5624017808010,5639163587646), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9592486045502,9594351158700)⟩,⟨powerIntervalFromScaled (27349341409648941/250000000000000000:ℚ) (387111771385,388995565947), powerIntervalFromScaled (282644109599612769/500000000000000000:ℚ) (4324787167664,4330202654924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6322014844141,6335575824678), powerIntervalFromScaled (519/500:ℚ) (10826806200267,10830844895689)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (247744257793062769/500000000000000000:ℚ) (3563336823925,3568830534292)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB3T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB3T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB3T3Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10826806200267,10830844895689), powerIntervalFromScaled (3983898929/3212184000:ℚ) (15818737575209,15852833574629)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4575933574629/10000000000000:ℚ) (3170155132207,3175596912953)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9592486045502,9594351158700), powerIntervalFromScaled (15383866283/12848736000:ℚ) (14674957181422,14701406752794)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1712253376397/5000000000000:ℚ) (2070615439660,2075489159841)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10826806200267,10830844895689), powerIntervalFromScaled (8151707669/6424368000:ℚ) (16606600484304,16646192766724)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1342323191681/2500000000000:ℚ) (4009752754462,4015227113949)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (3983898929/3212184000:ℚ) (15818737575209,15852833574629), powerIntervalFromScaled (574496653/428291200:ℚ) (18692956232881,18747936446933)⟩,⟨powerIntervalFromScaled (157293339495128549/500000000000000000:ℚ) (1827837849463,1832481284176), powerIntervalFromScaled (689056435052034721/1000000000000000000:ℚ) (5785195983096,5789924764547)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15383866283/12848736000:ℚ) (14674957181422,14701406752794), powerIntervalFromScaled (15788353/12092928:ℚ) (17646777845864,17693896071381)⟩,⟨powerIntervalFromScaled (100104319805778549/500000000000000000:ℚ) (940893512678,944219390778), powerIntervalFromScaled (583652397496834721/1000000000000000000:ℚ) (4532810340729,4538168009164)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8151707669/6424368000:ℚ) (16606600484304,16646192766724), powerIntervalFromScaled (5928876341/4282912000:ℚ) (19990644854306,20055760563652)⟩,⟨powerIntervalFromScaled (196686484949878549/500000000000000000:ℚ) (2538469165267,2543670362790), powerIntervalFromScaled (819838846723934721/1000000000000000000:ℚ) (7468363328349,7471618768925)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066)⟩ ![
    ⟨⟨powerIntervalFromScaled (574496653/428291200:ℚ) (18692956232881,18747936446933), powerIntervalFromScaled (17884551527/12848736000:ℚ) (20225794533088,20292790302203)⟩,⟨powerIntervalFromScaled (273876207852240123/500000000000000000:ℚ) (4129085984084,4134542239445), powerIntervalFromScaled (763354467771327763/1000000000000000000:ℚ) (6724626288127,6728611210989)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15788353/12092928:ℚ) (17646777845864,17693896071381), powerIntervalFromScaled (69883017809/51394944000:ℚ) (19242042563740,19301261001466)⟩,⟨powerIntervalFromScaled (221567288501390123/500000000000000000:ℚ) (3024056694555,3029461071771), powerIntervalFromScaled (664201537697627763/1000000000000000000:ℚ) (5481161376474,5486083784024)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5928876341/4282912000:ℚ) (19990644854306,20055760563652), powerIntervalFromScaled (37056471731/25697472000:ℚ) (21807902963571,21887877161226)⟩,⟨powerIntervalFromScaled (338760638923490123/500000000000000000:ℚ) (5643441624363,5648263727748), powerIntervalFromScaled (922863153673627763/1000000000000000000:ℚ) (8887300092204,8888865369680)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (17884551527/12848736000:ℚ) (20225794533088,20292790302203), powerIntervalFromScaled (2316775433/1606092000:ℚ) (21822866631437,21902966237919)⟩,⟨powerIntervalFromScaled (25490392251253313/40000000000000000:ℚ) (5157584501824,5162685292238), powerIntervalFromScaled (870349353414789741/1000000000000000000:ℚ) (8154188604030,8156673067083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69883017809/51394944000:ℚ) (19242042563740,19301261001466), powerIntervalFromScaled (9083191921/6424368000:ℚ) (20910730810138,20983275950613)⟩,⟨powerIntervalFromScaled (21555384373861313/40000000000000000:ℚ) (4031228921045,4036700409040), powerIntervalFromScaled (778380324684189741/1000000000000000000:ℚ) (6920033724136,6923838344349)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37056471731/25697472000:ℚ) (21807902963571,21887877161226), powerIntervalFromScaled (4817460677/3212184000:ℚ) (23709251141775,23805538752679)⟩,⟨powerIntervalFromScaled (31818825973185313/40000000000000000:ℚ) (7144450573771,7148037983432), powerIntervalFromScaled (1060606604890789741/1000000000000000000:ℚ) (10901734519044,10903141895884)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB3T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (17/32:ℚ) (2583091189694,2599481606079)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (21822866631437,21902966237919), powerIntervalFromScaled (443741869/302323200:ℚ) (22645584054342,22732652616275)⟩,⟨powerIntervalFromScaled (761455721907777249/1000000000000000000:ℚ) (6700061121679,6704068116561), powerIntervalFromScaled (889725192562812221/1000000000000000000:ℚ) (8422332078477,8424491294010)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9083191921/6424368000:ℚ) (20910730810138,20983275950613), powerIntervalFromScaled (29622717659/20557977600:ℚ) (21772726030641,21852405605859)⟩,⟨powerIntervalFromScaled (670242139777877249/1000000000000000000:ℚ) (5554569202696,5559447112855), powerIntervalFromScaled (801700491521212221/1000000000000000000:ℚ) (7226823223307,7230328249794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/3212184000:ℚ) (23709251141775,23805538752679), powerIntervalFromScaled (4621328501/3023232000:ℚ) (24691594013928,24796596850655)⟩,⟨powerIntervalFromScaled (950094172941577249/1000000000000000000:ℚ) (9275310653410,9276352442925), powerIntervalFromScaled (1096119616000812221/1000000000000000000:ℚ) (11441505142300,11443809045093)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2583091189694,2599481606079), powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352)⟩ ![
    ⟨⟨powerIntervalFromScaled (443741869/302323200:ℚ) (22645584054342,22732652616275), powerIntervalFromScaled (6394618467/4282912000:ℚ) (23484471222063,23578791432326)⟩,⟨powerIntervalFromScaled (50360928897041207/62500000000000000:ℚ) (7280858565756,7284308788411), powerIntervalFromScaled (469448266430998657/500000000000000000:ℚ) (9115116253381,9116377162907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29622717659/20557977600:ℚ) (21772726030641,21852405605859), powerIntervalFromScaled (75448052927/51394944000:ℚ) (22653216297754,22740350180400)⟩,⟨powerIntervalFromScaled (44905566248909957/62500000000000000:ℚ) (6151935650437,6156399248369), powerIntervalFromScaled (427526203834698657/500000000000000000:ℚ) (7944461055427,7947190766417)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4621328501/3023232000:ℚ) (24691594013928,24796596850655), powerIntervalFromScaled (13340966367/8565824000:ℚ) (25695119601843,25809216751738)⟩,⟨powerIntervalFromScaled (63148491144453707/62500000000000000:ℚ) (10152612304714,10152842221126), powerIntervalFromScaled (580969532401598657/500000000000000000:ℚ) (12463581671200,12467686295165)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB3T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352), powerIntervalFromScaled (19/32:ℚ) (3277266452893,3294395349510)⟩ ![
    ⟨⟨powerIntervalFromScaled (6394618467/4282912000:ℚ) (23484471222063,23578791432326), powerIntervalFromScaled (39017362739/25697472000:ℚ) (24339564073510,24441422069504)⟩,⟨powerIntervalFromScaled (84925145303740681/100000000000000000:ℚ) (7865385385028,7868205432526), powerIntervalFromScaled (493629093786407383/500000000000000000:ℚ) (9813322466272,9813598550544)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75448052927/51394944000:ℚ) (22653216297754,22740350180400), powerIntervalFromScaled (153678623413/102789888000:ℚ) (23552246418008,23647158766503)⟩,⟨powerIntervalFromScaled (76612596060650681/100000000000000000:ℚ) (6760534199001,6764486617596), powerIntervalFromScaled (453915928636357383/500000000000000000:ℚ) (8675402892830,8677243458368)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13340966367/8565824000:ℚ) (25695119601843,25809216751738), powerIntervalFromScaled (81529011887/51394944000:ℚ) (26719879475311,26843454991774)⟩,⟨powerIntervalFromScaled (107031629101540681/100000000000000000:ℚ) (11048488129486,11050135374414), powerIntervalFromScaled (613730739899907383/500000000000000000:ℚ) (13508288752485,13514363786362)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3277266452893,3294395349510), powerIntervalFromScaled (39/64:ℚ) (3464600108992,3481803587133)⟩ ![
    ⟨⟨powerIntervalFromScaled (39017362739/25697472000:ℚ) (24339564073510,24441422069504), powerIntervalFromScaled (5245625161/3426329600:ℚ) (24773198717366,24878933972152)⟩,⟨powerIntervalFromScaled (913626898633598723/1000000000000000000:ℚ) (8756902413956,8758638001771), powerIntervalFromScaled (990629336588909283/1000000000000000000:ℚ) (9862603042278,9862806753902)⟩⟩,
    ⟨⟨powerIntervalFromScaled (153678623413/102789888000:ℚ) (23552246418008,23647158766503), powerIntervalFromScaled (62027952877/41115955200:ℚ) (24008727729419,24107652193273)⟩,⟨powerIntervalFromScaled (834895133083398723/1000000000000000000:ℚ) (7670777893579,7673815187646), powerIntervalFromScaled (913501158701009283/1000000000000000000:ℚ) (8755131466978,8756869347970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81529011887/51394944000:ℚ) (26719879475311,26843454991774), powerIntervalFromScaled (54847079153/34263296000:ℚ) (27240238158376,27368698411079)⟩,⟨powerIntervalFromScaled (1151658438813698723/1000000000000000000:ℚ) (12302110571287,12305922085269), powerIntervalFromScaled (1239605780481609283/1000000000000000000:ℚ) (13704842745999,13711302321253)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3464600108992,3481803587133), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (5245625161/3426329600:ℚ) (24773198717366,24878933972152), powerIntervalFromScaled (9916753669/6424368000:ℚ) (25210898021974,25320583341819)⟩,⟨powerIntervalFromScaled (233808799148926073/250000000000000000:ℚ) (9062930637067,9064262025207), powerIntervalFromScaled (31677151390343161/31250000000000000:ℚ) (10201200527874,10201504367770)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62027952877/41115955200:ℚ) (24008727729419,24107652193273), powerIntervalFromScaled (39115285243/25697472000:ℚ) (24469860484715,24572879683915)⟩,⟨powerIntervalFromScaled (214697024450251073/250000000000000000:ℚ) (7995517682013,7998188441303), powerIntervalFromScaled (29340577459393161/31250000000000000:ℚ) (9115144013175,9116404885091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54847079153/34263296000:ℚ) (27240238158376,27368698411079), powerIntervalFromScaled (20753056393/12848736000:ℚ) (27765924379293,27899367212655)⟩,⟨powerIntervalFromScaled (295484785174176073/250000000000000000:ℚ) (12779623688813,12784311039085), powerIntervalFromScaled (39735850986705661/31250000000000000:ℚ) (14226104671261,14233604344850)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB3T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB3T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (41/64:ℚ) (3855958126392,3873167421735)⟩ ![
    ⟨⟨powerIntervalFromScaled (9916753669/6424368000:ℚ) (25210898021974,25320583341819), powerIntervalFromScaled (79983681289/51394944000:ℚ) (25652666334532,25766374944155)⟩,⟨powerIntervalFromScaled (191325317043153157/200000000000000000:ℚ) (9369174783053,9370086260448), powerIntervalFromScaled (64780994961876649/62500000000000000:ℚ) (10540037948505,10540866850405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39115285243/25697472000:ℚ) (24469860484715,24572879683915), powerIntervalFromScaled (18570870559/12092928000:ℚ) (24935650088051,25042847161925)⟩,⟨powerIntervalFromScaled (176504566297973157/200000000000000000:ℚ) (8322334643714,8324616662714), powerIntervalFromScaled (60258946322939149/62500000000000000:ℚ) (9477552927824,9478312200191)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20753056393/12848736000:ℚ) (27765924379293,27899367212655), powerIntervalFromScaled (167507664829/102789888000:ℚ) (28296944356869,28435468216986)⟩,⟨powerIntervalFromScaled (242425844189533157/200000000000000000:ℚ) (13261433528932,13267031688590), powerIntervalFromScaled (81462827917070399/62500000000000000:ℚ) (14752136279549,14760714580945)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3855958126392,3873167421735), powerIntervalFromScaled (21/32:ℚ) (4060021534771,4077158959396)⟩ ![
    ⟨⟨powerIntervalFromScaled (79983681289/51394944000:ℚ) (25652666334532,25766374944155), powerIntervalFromScaled (13438888871/8565824000:ℚ) (26098507971378,26216313511368)⟩,⟨powerIntervalFromScaled (244449873690268119/250000000000000000:ℚ) (9675474080356,9675950641258), powerIntervalFromScaled (132388601147712569/125000000000000000:ℚ) (10879152312562,10880523040557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18570870559/12092928000:ℚ) (24935650088051,25042847161925), powerIntervalFromScaled (159243658531/102789888000:ℚ) (25406101901934,25517560505675)⟩,⟨powerIntervalFromScaled (226524467528243119/250000000000000000:ℚ) (8651064045088,8652935740074), powerIntervalFromScaled (123654188576550069/125000000000000000:ℚ) (9842188798571,9842422534861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167507664829/102789888000:ℚ) (28296944356869,28435468216986), powerIntervalFromScaled (28165146419/17131648000:ℚ) (28833304261764,28977008192351)⟩,⟨powerIntervalFromScaled (310556824248693119/250000000000000000:ℚ) (13747390181922,13753933555782), powerIntervalFromScaled (166897284660000069/125000000000000000:ℚ) (15282783563154,15292478434412)⟩⟩])

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB3T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4060021534771,4077158959396), powerIntervalFromScaled (43/64:ℚ) (4269699893373,4286713570448)⟩ ![
    ⟨⟨powerIntervalFromScaled (13438888871/8565824000:ℚ) (26098507971378,26216313511368), powerIntervalFromScaled (81282985163/51394944000:ℚ) (26548427218455,26670403742722)⟩,⟨powerIntervalFromScaled (62422024656996843/62500000000000000:ℚ) (9981672012744,9981699350250), powerIntervalFromScaled (1081505805817609101/1000000000000000000:ℚ) (11218381100979,11220309678801)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159243658531/102789888000:ℚ) (25406101901934,25517560505675), powerIntervalFromScaled (321269834621/205579776000:ℚ) (25881221247911,25997025549143)⟩,⟨powerIntervalFromScaled (58094486722971843/62500000000000000:ℚ) (8981546021831,8982986427798), powerIntervalFromScaled (1014167986459709101/1000000000000000000:ℚ) (10208571845187,10208886930327)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28165146419/17131648000:ℚ) (28833304261764,28977008192351), powerIntervalFromScaled (170474092199/102789888000:ℚ) (29375010217282,29523993855682)⟩,⟨powerIntervalFromScaled (79514501471909343/62500000000000000:ℚ) (14237347683388,14244870109770), powerIntervalFromScaled (1366864817113609101/1000000000000000000:ℚ) (15817896378284,15828745175351)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4269699893373,4286713570448), powerIntervalFromScaled (87/128:ℚ) (4376650483884,4393582368467)⟩ ![
    ⟨⟨powerIntervalFromScaled (81282985163/51394944000:ℚ) (26548427218455,26670403742722), powerIntervalFromScaled (54405207421/34263296000:ℚ) (26774917276989,26899007192087)⟩,⟨powerIntervalFromScaled (1031692831735844877/1000000000000000000:ℚ) (10468449968108,10469166560335), powerIntervalFromScaled (1080720931932920163/1000000000000000000:ℚ) (11206437275952,11208345948883)⟩⟩,
    ⟨⟨powerIntervalFromScaled (321269834621/205579776000:ℚ) (25881221247911,25997025549143), powerIntervalFromScaled (645322186801/411159552000:ℚ) (26120532897380,26238541769429)⟩,⟨powerIntervalFromScaled (964972234681444877/1000000000000000000:ℚ) (9489531652949,9490273988752), powerIntervalFromScaled (1014674389667120163/1000000000000000000:ℚ) (10216052128974,10216378633740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170474092199/102789888000:ℚ) (29375010217282,29523993855682), powerIntervalFromScaled (114143799361/68526592000:ℚ) (29647869864799,29799530905542)⟩,⟨powerIntervalFromScaled (1314351131618544877/1000000000000000000:ℚ) (14934270791915,14943229161940), powerIntervalFromScaled (1370773303278420163/1000000000000000000:ℚ) (15884306996274,15895300913365)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4376650483884,4393582368467), powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561)⟩ ![
    ⟨⟨powerIntervalFromScaled (54405207421/34263296000:ℚ) (26774917276989,26899007192087), powerIntervalFromScaled (819326371/513949440:ℚ) (27002428331768,27128650305035)⟩,⟨powerIntervalFromScaled (1042132796805705591/1000000000000000000:ℚ) (10624251115373,10625213065486), powerIntervalFromScaled (272906133021596301/250000000000000000:ℚ) (11372725127723,11374912632409)⟩⟩,
    ⟨⟨powerIntervalFromScaled (645322186801/411159552000:ℚ) (26120532897380,26238541769429), powerIntervalFromScaled (16202617609/10278988800:ℚ) (26361013407227,26481248082638)⟩,⟨powerIntervalFromScaled (976694358844805591/1000000000000000000:ℚ) (9659408825809,9659908561146), powerIntervalFromScaled (256721077461671301/250000000000000000:ℚ) (10396936826823,10397541958748)⟩⟩,
    ⟨⟨powerIntervalFromScaled (114143799361/68526592000:ℚ) (29647869864799,29799530905542), powerIntervalFromScaled (42989326471/25697472000:ℚ) (29922068300145,30076431873400)⟩,⟨powerIntervalFromScaled (1329428055586705591/1000000000000000000:ℚ) (15186306048182,15195795832823), powerIntervalFromScaled (346600672230721301/250000000000000000:ℚ) (16150755636307,16162335961022)⟩⟩]))

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB3T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB3T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561), powerIntervalFromScaled (89/128:ℚ) (4594785894645,4611513441073)⟩ ![
    ⟨⟨powerIntervalFromScaled (819326371/513949440:ℚ) (27002428331768,27128650305035), powerIntervalFromScaled (164514926137/102789888000:ℚ) (27230960910189,27359333659926)⟩,⟨powerIntervalFromScaled (1052517073940438863/1000000000000000000:ℚ) (10779946433809,10781156993337), powerIntervalFromScaled (1102473078061908923/1000000000000000000:ℚ) (11538945457793,11541415320426)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16202617609/10278988800:ℚ) (26361013407227,26481248082638), powerIntervalFromScaled (650887221919/411159552000:ℚ) (26602663431419,26725145205849)⟩,⟨powerIntervalFromScaled (988375581486338863/1000000000000000000:ℚ) (9829648162384,9829900311780), powerIntervalFromScaled (1039054232654208923/1000000000000000000:ℚ) (10578231887193,10579121007236)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42989326471/25697472000:ℚ) (29922068300145,30076431873400), powerIntervalFromScaled (345397825453/205579776000:ℚ) (30197606275757,30354697584801)⟩,⟨powerIntervalFromScaled (1344481070778138863/1000000000000000000:ℚ) (15439277676744,15449307152779), powerIntervalFromScaled (1402009470549408923/1000000000000000000:ℚ) (16418223232344,16430398832185)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4594785894645,4611513441073), powerIntervalFromScaled (45/64:ℚ) (4705975210774,4722579849912)⟩ ![
    ⟨⟨powerIntervalFromScaled (164514926137/102789888000:ℚ) (27230960910189,27359333659926), powerIntervalFromScaled (27527429679/17131648000:ℚ) (27460515537830,27591057833152)⟩,⟨powerIntervalFromScaled (132855685490521709/125000000000000000:ℚ) (10935517801494,10936980136244), powerIntervalFromScaled (222653274552395599/200000000000000000:ℚ) (11705079484698,11707835142218)⟩⟩,
    ⟨⟨powerIntervalFromScaled (650887221919/411159552000:ℚ) (26602663431419,26725145205849), powerIntervalFromScaled (326834869739/205579776000:ℚ) (26845483621483,26970233853499)⟩,⟨powerIntervalFromScaled (125001967005896709/125000000000000000:ℚ) (10000230894250,10000231239483), powerIntervalFromScaled (210236794959335599/200000000000000000:ℚ) (10759918451069,10761096840773)⟩⟩,
    ⟨⟨powerIntervalFromScaled (345397825453/205579776000:ℚ) (30197606275757,30354697584801), powerIntervalFromScaled (57813506523/34263296000:ℚ) (30474484541252,30634328862230)⟩,⟨powerIntervalFromScaled (169938752560121709/125000000000000000:ℚ) (15693168697691,15703746071281), powerIntervalFromScaled (283518695133955599/200000000000000000:ℚ) (16686692382387,16699472052755)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4705975210774,4722579849912), powerIntervalFromScaled (91/128:ℚ) (4818581895164,4835049562975)⟩ ![
    ⟨⟨powerIntervalFromScaled (27527429679/17131648000:ℚ) (27460515537830,27591057833152), powerIntervalFromScaled (165814230011/102789888000:ℚ) (27691092738469,27823823399152)⟩,⟨powerIntervalFromScaled (42924713984634889/40000000000000000:ℚ) (11090947318922,11092664509415), powerIntervalFromScaled (562002110685713397/500000000000000000:ℚ) (11871108648503,11874153449009)⟩⟩,
    ⟨⟨powerIntervalFromScaled (326834869739/205579776000:ℚ) (26845483621483,26970233853499), powerIntervalFromScaled (656452257037/411159552000:ℚ) (27089474626530,27216514737404)⟩,⟨powerIntervalFromScaled (40464586319246889/40000000000000000:ℚ) (10170882204419,10171139876408), powerIntervalFromScaled (531636677598313397/500000000000000000:ℚ) (10941977898926,10943450760638)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57813506523/34263296000:ℚ) (30474484541252,30634328862230), powerIntervalFromScaled (348364252823/205579776000:ℚ) (30752703843453,30915326525145)⟩,⟨powerIntervalFromScaled (54980589998322889/40000000000000000:ℚ) (15947962330911,15959095737741), powerIntervalFromScaled (716577266985363397/500000000000000000:ℚ) (16956145882569,16969538346879)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4818581895164,4835049562975), powerIntervalFromScaled (23/32:ℚ) (4932608142184,4948924597562)⟩ ![
    ⟨⟨powerIntervalFromScaled (165814230011/102789888000:ℚ) (27691092738469,27823823399152), powerIntervalFromScaled (41615970487/25697472000:ℚ) (27922693034095,28057630930424)⟩,⟨powerIntervalFromScaled (541666997952215411/500000000000000000:ℚ) (11246217304334,11248192346249), powerIntervalFromScaled (283671607826662721/250000000000000000:ℚ) (12037014606213,12040351809385)⟩⟩,
    ⟨⟨powerIntervalFromScaled (656452257037/411159552000:ℚ) (27089474626530,27216514737404), powerIntervalFromScaled (164808693649/102789888000:ℚ) (27334637093269,27463988566777)⟩,⟨powerIntervalFromScaled (511586092355265411/500000000000000000:ℚ) (10341836373962,10342356128541), powerIntervalFromScaled (268830548735487721/250000000000000000:ℚ) (11124391844466,11126164301569)⟩⟩,
    ⟨⟨powerIntervalFromScaled (348364252823/205579776000:ℚ) (30752703843453,30915326525145), powerIntervalFromScaled (87461866627/51394944000:ℚ) (31032264926411,31197691389993)⟩,⟨powerIntervalFromScaled (694747553201415411/500000000000000000:ℚ) (16203641991035,16215339496460), powerIntervalFromScaled (362173119315887721/250000000000000000:ℚ) (17226566722192,17240580631990)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB3T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4932608142184,4948924597562), powerIntervalFromScaled (93/128:ℚ) (5048056125565,5064206951780)⟩ ![
    ⟨⟨powerIntervalFromScaled (41615970487/25697472000:ℚ) (27922693034095,28057630930424), powerIntervalFromScaled (11140902259/6852659200:ℚ) (28155316944920,28292480997539)⟩,⟨powerIntervalFromScaled (54674687483211059/50000000000000000:ℚ) (11401310289218,11403546093834), powerIntervalFromScaled (143164101520994063/125000000000000000:ℚ) (12202779227389,12206412004909)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164808693649/102789888000:ℚ) (27334637093269,27463988566777), powerIntervalFromScaled (132403458431/82231910400:ℚ) (27580971666029,27712656048253)⟩,⟨powerIntervalFromScaled (51734407779081059/50000000000000000:ℚ) (10513075764199,10513862281159), powerIntervalFromScaled (135916289654919063/125000000000000000:ℚ) (11307142128662,11309219225807)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87461866627/51394944000:ℚ) (31032264926411,31197691389993), powerIntervalFromScaled (117110226731/68526592000:ℚ) (31313168531422,31481424270238)⟩,⟨powerIntervalFromScaled (70222546944791059/50000000000000000:ℚ) (16460191282565,16472460881757), powerIntervalFromScaled (183025892429731563/125000000000000000:ℚ) (17497938078992,17512582014075)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (5048056125565,5064206951780), powerIntervalFromScaled (47/64:ℚ) (5164927998811,5180898604926)⟩ ![
    ⟨⟨powerIntervalFromScaled (11140902259/6852659200:ℚ) (28155316944920,28292480997539), powerIntervalFromScaled (83881592911/51394944000:ℚ) (28388964989391,28528374169158)⟩,⟨powerIntervalFromScaled (551798469856549953/500000000000000000:ℚ) (11556209013989,11558708408633), powerIntervalFromScaled (231176635138392103/200000000000000000:ℚ) (12368384589900,12372316025877)⟩⟩,
    ⟨⟨powerIntervalFromScaled (132403458431/82231910400:ℚ) (27580971666029,27712656048253), powerIntervalFromScaled (332399904857/205579776000:ℚ) (27828478986778,27962517885905)⟩,⟨powerIntervalFromScaled (523081205911999953/500000000000000000:ℚ) (10684582960202,10685640843551), powerIntervalFromScaled (219859509473332103/200000000000000000:ℚ) (11490210814002,11492597517343)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117110226731/68526592000:ℚ) (31313168531422,31481424270238), powerIntervalFromScaled (176406946939/102789888000:ℚ) (31595415397058,31766525976383)⟩,⟨powerIntervalFromScaled (709691049181649953/500000000000000000:ℚ) (16717593995203,16730443613301), powerIntervalFromScaled (295939671282892103/200000000000000000:ℚ) (17770243314550,17785525783089)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5164927998811,5180898604926), powerIntervalFromScaled (95/128:ℚ) (5283225895601,5299001517867)⟩ ![
    ⟨⟨powerIntervalFromScaled (83881592911/51394944000:ℚ) (28388964989391,28528374169158), powerIntervalFromScaled (168412837759/102789888000:ℚ) (28623637684207,28765311012044)⟩,⟨powerIntervalFromScaled (1113643396770756277/1000000000000000000:ℚ) (11710896423823,11713662152318), powerIntervalFromScaled (1166397335706482341/1000000000000000000:ℚ) (12533812975849,12538046067253)⟩⟩,
    ⟨⟨powerIntervalFromScaled (332399904857/205579776000:ℚ) (27828478986778,27962517885905), powerIntervalFromScaled (667582327273/411159552000:ℚ) (28077159695140,28213574781265)⟩,⟨powerIntervalFromScaled (1057594796509456277/1000000000000000000:ℚ) (10856340765137,10857674543360), powerIntervalFromScaled (1111223712628582341/1000000000000000000:ℚ) (11673580179008,11676281376446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176406946939/102789888000:ℚ) (31595415397058,31766525976383), powerIntervalFromScaled (354297107563/205579776000:ℚ) (31879006259179,32052997315993)⟩,⟨powerIntervalFromScaled (1434288437537456277/1000000000000000000:ℚ) (16975834099360,16989271591621), powerIntervalFromScaled (1495165966101382341/1000000000000000000:ℚ) (18043465969894,18059395408562)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5283225895601,5299001517867), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (168412837759/102789888000:ℚ) (28623637684207,28765311012044), powerIntervalFromScaled (1761067601/1070728000:ℚ) (28859335544328,29003292091075)⟩,⟨powerIntervalFromScaled (224726590683850311/200000000000000000:ℚ) (11865355664652,11868390387774), powerIntervalFromScaled (1176855108086470831/1000000000000000000:ℚ) (12699046867647,12703584524733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (667582327273/411159552000:ℚ) (28077159695140,28213574781265), powerIntervalFromScaled (20948901401/12848736000:ℚ) (28327014428416,28465827433345)⟩,⟨powerIntervalFromScaled (213797030902510311/200000000000000000:ℚ) (11028332194839,11029946321170), powerIntervalFromScaled (1123108642313470831/1000000000000000000:ℚ) (11857232712969,11860253214399)⟩⟩,
    ⟨⟨powerIntervalFromScaled (354297107563/205579776000:ℚ) (31879006259179,32052997315993), powerIntervalFromScaled (3706045013/2141456000:ℚ) (32163941850962,32340839093721)⟩,⟨powerIntervalFromScaled (289833962183290311/200000000000000000:ℚ) (17234895741809,17248928893766), powerIntervalFromScaled (1510609808351070831/1000000000000000000:ℚ) (18317589761272,18334174535371)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB3T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB3T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB3T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB3T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (97/128:ℚ) (5524108197747,5539448876629)⟩ ![
    ⟨⟨powerIntervalFromScaled (1761067601/1070728000:ℚ) (28859335544328,29003292091075), powerIntervalFromScaled (169712141633/102789888000:ℚ) (29096059082989,29242317969258)⟩,⟨powerIntervalFromScaled (1133565444064224299/1000000000000000000:ℚ) (12019570079305,12022876375235), powerIntervalFromScaled (593628155355553021/500000000000000000:ℚ) (12864068944220,12868913990970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20948901401/12848736000:ℚ) (28327014428416,28465827433345), powerIntervalFromScaled (673147362391/411159552000:ℚ) (28578043821597,28719276538657)⟩,⟨powerIntervalFromScaled (1080333332473024299/1000000000000000000:ℚ) (11200540472625,11202439325312), powerIntervalFromScaled (567476083825503021/500000000000000000:ℚ) (12041151110884,12044495648441)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3706045013/2141456000:ℚ) (32163941850962,32340839093721), powerIntervalFromScaled (357263534933/205579776000:ℚ) (32450222902915,32630052111327)⟩,⟨powerIntervalFromScaled (1464026074727624299/1000000000000000000:ℚ) (17494763241535,17509399769149), powerIntervalFromScaled (763014862459003021/500000000000000000:ℚ) (18592598576053,18609846979645)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5524108197747,5539448876629), powerIntervalFromScaled (49/64:ℚ) (5646696774802,5661797155260)⟩ ![
    ⟨⟨powerIntervalFromScaled (169712141633/102789888000:ℚ) (29096059082989,29242317969258), powerIntervalFromScaled (17036179357/10278988800:ℚ) (29333808811712,29482389207742)⟩,⟨powerIntervalFromScaled (57172035244869253/50000000000000000:ℚ) (12173523203784,12177103568565), powerIntervalFromScaled (1197600763422468557/1000000000000000000:ℚ) (13028862077358,13034017251917)⟩⟩,
    ⟨⟨powerIntervalFromScaled (673147362391/411159552000:ℚ) (28578043821597,28719276538657), powerIntervalFromScaled (13518597599/8223191040:ℚ) (28830248507387,28973922791230)⟩,⟨powerIntervalFromScaled (54581958937909253/50000000000000000:ℚ) (11372949024294,11375136906877), powerIntervalFromScaled (1146754121771268557/1000000000000000000:ℚ) (12225318268606,12228991496920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (357263534933/205579776000:ℚ) (32450222902915,32630052111327), powerIntervalFromScaled (179373374309/102789888000:ℚ) (32737850142903,32920637167699)⟩,⟨powerIntervalFromScaled (73942854344499253/50000000000000000:ℚ) (17755421085700,17770668635521), powerIntervalFromScaled (1541425559418168557/1000000000000000000:ℚ) (18868476468794,18886396724838)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5646696774802,5661797155260), powerIntervalFromScaled (99/128:ℚ) (5770719719522,5785564359984)⟩ ![
    ⟨⟨powerIntervalFromScaled (17036179357/10278988800:ℚ) (29333808811712,29482389207742), powerIntervalFromScaled (57003815169/34263296000:ℚ) (29572585240317,29723506365834)⟩,⟨powerIntervalFromScaled (72078660866260269/62500000000000000:ℚ) (12327198763681,12331055611679), powerIntervalFromScaled (603944143992876631/500000000000000000:ℚ) (13193409328201,13198877283317)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13518597599/8223191040:ℚ) (28830248507387,28973922791230), powerIntervalFromScaled (39924258677/24185856000:ℚ) (29083629116220,29229766882630)⟩,⟨powerIntervalFromScaled (68931408964229019/62500000000000000:ℚ) (11545541473350,11548022614935), powerIntervalFromScaled (579257169832676631/500000000000000000:ℚ) (12409717278180,12413723774634)⟩⟩,
    ⟨⟨powerIntervalFromScaled (179373374309/102789888000:ℚ) (32737850142903,32920637167699), powerIntervalFromScaled (120076654101/68526592000:ℚ) (33026824296168,33212595058882)⟩,⟨powerIntervalFromScaled (93353919186204019/62500000000000000:ℚ) (18016853925787,18032720075112), powerIntervalFromScaled (778398578645276631/500000000000000000:ℚ) (19145207657457,19163807917940)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5770719719522,5785564359984), powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776)⟩ ![
    ⟨⟨powerIntervalFromScaled (57003815169/34263296000:ℚ) (29572585240317,29723506365834), powerIntervalFromScaled (42915274361/25697472000:ℚ) (29812388876938,29965670001007)⟩,⟨powerIntervalFromScaled (145377361326034407/125000000000000000:ℚ) (12480580670708,12484716335075), powerIntervalFromScaled (609059354024961791/500000000000000000:ℚ) (13357693943836,13363477247302)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39924258677/24185856000:ℚ) (29083629116220,29229766882630), powerIntervalFromScaled (170373728767/102789888000:ℚ) (29338186276273,29486809501978)⟩,⟨powerIntervalFromScaled (139265409774821907/125000000000000000:ℚ) (11718301636398,11721080191938), powerIntervalFromScaled (585116329073511791/500000000000000000:ℚ) (12594331423363,12598675688351)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120076654101/68526592000:ℚ) (33026824296168,33212595058882), powerIntervalFromScaled (90428293997/51394944000:ℚ) (33317146085346,33505926578093)⟩,⟨powerIntervalFromScaled (188555349524171907/125000000000000000:ℚ) (18279046573862,18295538830900), powerIntervalFromScaled (786072182879261791/500000000000000000:ℚ) (19422776519740,19442064865819)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB3T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776), powerIntervalFromScaled (101/128:ℚ) (6023076855082,6037363027214)⟩ ![
    ⟨⟨powerIntervalFromScaled (42915274361/25697472000:ℚ) (29812388876938,29965670001007), powerIntervalFromScaled (172310749381/102789888000:ℚ) (30053220228030,30208880668917)⟩,⟨powerIntervalFromScaled (586360748238952217/500000000000000000:ℚ) (12633653019376,12638069752509), powerIntervalFromScaled (12282918491100551/10000000000000000:ℚ) (13521699354014,13527800489116)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170373728767/102789888000:ℚ) (29338186276273,29486809501978), powerIntervalFromScaled (684277432627/411159552000:ℚ) (29593920613489,29745051335973)⟩,⟨powerIntervalFromScaled (562650618205702217/500000000000000000:ℚ) (11891213518723,11894293569299), powerIntervalFromScaled (11819089158156551/10000000000000000:ℚ) (12779144175322,12783830632512)⟩⟩,
    ⟨⟨powerIntervalFromScaled (90428293997/51394944000:ℚ) (33317146085346,33505926578093), powerIntervalFromScaled (363196389673/205579776000:ℚ) (33608816230491,33800632515745)⟩,⟨powerIntervalFromScaled (761598608659352217/500000000000000000:ℚ) (18541983998970,18559109803001), powerIntervalFromScaled (15874670337928551/10000000000000000:ℚ) (19701167589544,19721152031683)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (6023076855082,6037363027214), powerIntervalFromScaled (203/256:ℚ) (6087065785274,6101202431135)⟩ ![
    ⟨⟨powerIntervalFromScaled (172310749381/102789888000:ℚ) (30053220228030,30208880668917), powerIntervalFromScaled (345271150699/205579776000:ℚ) (30174021454314,30330878813297)⟩,⟨powerIntervalFromScaled (237921105169267437/200000000000000000:ℚ) (12901434650843,12906349741152), powerIntervalFromScaled (613090763729478971/500000000000000000:ℚ) (13487625613599,13493660469593)⟩⟩,
    ⟨⟨powerIntervalFromScaled (684277432627/411159552000:ℚ) (29593920613489,29745051335973), powerIntervalFromScaled (1371337382813/822319104000:ℚ) (29722229418533,29874622172397)⟩,⟨powerIntervalFromScaled (228735112878447437/200000000000000000:ℚ) (12177192201802,12180779133895), powerIntervalFromScaled (590277931684478971/500000000000000000:ℚ) (12757684059393,12762330575284)⟩⟩,
    ⟨⟨powerIntervalFromScaled (363196389673/205579776000:ℚ) (33608816230491,33800632515745), powerIntervalFromScaled (727875993031/411159552000:ℚ) (33755157160865,33948501137730)⟩,⟨powerIntervalFromScaled (309033025218487437/200000000000000000:ℚ) (18935680825888,18953765665569), powerIntervalFromScaled (793971879951128971/500000000000000000:ℚ) (19709849244725,19729855489939)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (203/256:ℚ) (6087065785274,6101202431135), powerIntervalFromScaled (51/64:ℚ) (6151415073691,6165398188783)⟩ ![
    ⟨⟨powerIntervalFromScaled (345271150699/205579776000:ℚ) (30174021454314,30330878813297), powerIntervalFromScaled (1695690209/1007744000:ℚ) (30295079798384,30453138923415)⟩,⟨powerIntervalFromScaled (1194446357080529873/1000000000000000000:ℚ) (12978539780022,12983599918960), powerIntervalFromScaled (615595785400968147/500000000000000000:ℚ) (13568563561903,13574756065761)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1371337382813/822319104000:ℚ) (29722229418533,29874622172397), powerIntervalFromScaled (343529975093/205579776000:ℚ) (29850832751590,30004493068904)⟩,⟨powerIntervalFromScaled (1149267153502429873/1000000000000000000:ℚ) (12264648448605,12268392411752), powerIntervalFromScaled (593163492675418147/500000000000000000:ℚ) (12849296985300,12854114386220)⟩⟩,
    ⟨⟨powerIntervalFromScaled (727875993031/411159552000:ℚ) (33755157160865,33948501137730), powerIntervalFromScaled (3575290229/2015488000:ℚ) (33901835449089,34096713659471)⟩,⟨powerIntervalFromScaled (1552559927735629873/1000000000000000000:ℚ) (19068797777309,19087209674884), powerIntervalFromScaled (797774522203768147/500000000000000000:ℚ) (19848513596063,19868868857590)⟩⟩]))

private theorem secondRRRLLRLChecked : secondRRRLLRL.check smallRowParametersB3T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRRLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6151415073691,6165398188783), powerIntervalFromScaled (205/256:ℚ) (6216124968332,6229950527880)⟩ ![
    ⟨⟨powerIntervalFromScaled (1695690209/1007744000:ℚ) (30295079798384,30453138923415), powerIntervalFromScaled (346570454573/205579776000:ℚ) (30416395323080,30575661068221)⟩,⟨powerIntervalFromScaled (29981817218997507/25000000000000000:ℚ) (13055559465640,13060765177537), powerIntervalFromScaled (1236187180377039621/1000000000000000000:ℚ) (13649421718196,13655772436722)⟩⟩,
    ⟨⟨powerIntervalFromScaled (343529975093/205579776000:ℚ) (29850832751590,30004493068904), powerIntervalFromScaled (1376902417931/822319104000:ℚ) (29979730690284,30134664110657)⟩,⟨powerIntervalFromScaled (28871199602012507/25000000000000000:ℚ) (12352134911965,12356036895025), powerIntervalFromScaled (1192087484620639621/1000000000000000000:ℚ) (12940949201517,12945938539836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3575290229/2015488000:ℚ) (33901835449089,34096713659471), powerIntervalFromScaled (730842420401/411159552000:ℚ) (34048851184453,34245270178990)⟩,⟨powerIntervalFromScaled (38998706345760007/25000000000000000:ℚ) (19202094378057,19220835170581), powerIntervalFromScaled (1603148091453939621/1000000000000000000:ℚ) (19987373043387,20008079267422)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (205/256:ℚ) (6216124968332,6229950527880), powerIntervalFromScaled (103/128:ℚ) (6281195716151,6294859675176)⟩ ![
    ⟨⟨powerIntervalFromScaled (346570454573/205579776000:ℚ) (30416395323080,30575661068221), powerIntervalFromScaled (34722010651/20557977600:ℚ) (30537968091139,30698445316557)⟩,⟨powerIntervalFromScaled (150510562699759707/125000000000000000:ℚ) (13132491779238,13137843578447), powerIntervalFromScaled (310292083775467173/250000000000000000:ℚ) (13730198084035,13736707573695)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1376902417931/822319104000:ℚ) (29979730690284,30134664110657), powerIntervalFromScaled (137968493549/82231910400:ℚ) (30108923312097,30265135382671)⟩,⟨powerIntervalFromScaled (145052254789809707/125000000000000000:ℚ) (12439649655383,12443710638039), powerIntervalFromScaled (299459335428317173/250000000000000000:ℚ) (13032638714246,13037801032891)⟩⟩,
    ⟨⟨powerIntervalFromScaled (730842420401/411159552000:ℚ) (34048851184453,34245270178990), powerIntervalFromScaled (366162817043/205579776000:ℚ) (34196204456086,34394170794139)⟩,⟨powerIntervalFromScaled (195916260966922207/125000000000000000:ℚ) (19335568801473,19354640317411), powerIntervalFromScaled (402685220715017173/250000000000000000:ℚ) (20126425713821,20147484837807)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6281195716151,6294859675176), powerIntervalFromScaled (207/256:ℚ) (6346627563072,6360125856462)⟩ ![
    ⟨⟨powerIntervalFromScaled (34722010651/20557977600:ℚ) (30537968091139,30698445316557), powerIntervalFromScaled (115956586149/68526592000:ℚ) (30659798165198,30821491737151)⟩,⟨powerIntervalFromScaled (604440888203268361/500000000000000000:ℚ) (13209334803044,13214833193972), powerIntervalFromScaled (1246135014000467881/1000000000000000000:ℚ) (13810890671692,13817559478642)⟩⟩,
    ⟨⟨powerIntervalFromScaled (137968493549/82231910400:ℚ) (30108923312097,30265135382671), powerIntervalFromScaled (1382467453049/822319104000:ℚ) (30238410694379,30395906969814)⟩,⟨powerIntervalFromScaled (582988649251168361/500000000000000000:ℚ) (12527190753175,12531411705955), powerIntervalFromScaled (1203576537266767881/1000000000000000000:ℚ) (13124363540498,13129699872971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (366162817043/205579776000:ℚ) (34196204456086,34394170794139), powerIntervalFromScaled (244602949257/137053184000:ℚ) (34343895352963,34543415602598)⟩,⟨powerIntervalFromScaled (787352706450618361/500000000000000000:ℚ) (19469219229917,19488623289158), powerIntervalFromScaled (1618327400545167881/1000000000000000000:ℚ) (20265669743490,20287083696135)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (207/256:ℚ) (6346627563072,6360125856462), powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576)⟩ ![
    ⟨⟨powerIntervalFromScaled (115956586149/68526592000:ℚ) (30659798165198,30821491737151), powerIntervalFromScaled (21782463149/12848736000:ℚ) (30781885607791,30944800398621)⟩,⟨powerIntervalFromScaled (4740876930055551/3906250000000000:ℚ) (13286086629899,13291732107034), powerIntervalFromScaled (39096474881313551/31250000000000000:ℚ) (13891497504062,13898326164179)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1382467453049/822319104000:ℚ) (30238410694379,30395906969814), powerIntervalFromScaled (86578123163/51394944000:ℚ) (30368192914342,30526978956805)⟩,⟨powerIntervalFromScaled (36610179594135033/31250000000000000:ℚ) (12614756290378,12619138174671), powerIntervalFromScaled (37790782875638551/31250000000000000:ℚ) (13216121707967,13221633078363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (244602949257/137053184000:ℚ) (34343895352963,34543415602598), powerIntervalFromScaled (45955753841/25697472000:ℚ) (34491923963900,34693004701879)⟩,⟨powerIntervalFromScaled (49439819152210033/31250000000000000:ℚ) (19603043854691,19622782268555), powerIntervalFromScaled (50809613328994801/31250000000000000:ℚ) (20405103277430,20426873978710)⟩⟩]))

private theorem secondRRRLLRRChecked : secondRRRLLRR.check smallRowParametersB3T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split secondRRRLLRL secondRRRLLRR

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB3T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLLRLChecked secondRRRLLRRChecked

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB3T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576), powerIntervalFromScaled (209/256:ℚ) (6478575532789,6491730219415)⟩ ![
    ⟨⟨powerIntervalFromScaled (21782463149/12848736000:ℚ) (30781885607791,30944800398621), powerIntervalFromScaled (349169062321/205579776000:ℚ) (30904230481350,31068371369476)⟩,⟨powerIntervalFromScaled (243686527133177973/200000000000000000:ℚ) (13362745363151,13368538411097), powerIntervalFromScaled (1256024860940788921/1000000000000000000:ℚ) (13972016614591,13979005653499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (86578123163/51394944000:ℚ) (30368192914342,30526978956805), powerIntervalFromScaled (1388032488167/822319104000:ℚ) (30498270049065,30658351428219)⟩,⟨powerIntervalFromScaled (235412673264197973/200000000000000000:ℚ) (12702344362618,12706888130695), powerIntervalFromScaled (1215022866815088921/1000000000000000000:ℚ) (13307911254942,13313598677962)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45955753841/25697472000:ℚ) (34491923963900,34693004701879), powerIntervalFromScaled (736775275141/411159552000:ℚ) (34640290377559,34842938189323)⟩,⟨powerIntervalFromScaled (317887294255357973/200000000000000000:ℚ) (19737040875925,19757115447174), powerIntervalFromScaled (1633481542925488921/1000000000000000000:ℚ) (20544724469497,20566853830668)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (209/256:ℚ) (6478575532789,6491730219415), powerIntervalFromScaled (105/128:ℚ) (6545092142344,6558068847941)⟩ ![
    ⟨⟨powerIntervalFromScaled (349169062321/205579776000:ℚ) (30904230481350,31068371369476), powerIntervalFromScaled (58303119043/34263296000:ℚ) (31026832848207,31192204718115)⟩,⟨powerIntervalFromScaled (1223186182221541371/1000000000000000000:ℚ) (13439309116582,13445250210083), powerIntervalFromScaled (1260947987554417259/1000000000000000000:ℚ) (14052446047183,14059595980281)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1388032488167/822319104000:ℚ) (30498270049065,30658351428219), powerIntervalFromScaled (695407502863/411159552000:ℚ) (30628642175491,30790024468483)⟩,⟨powerIntervalFromScaled (1182590138993041371/1000000000000000000:ℚ) (12789953076014,12794659671043), powerIntervalFromScaled (1220729962591217259/1000000000000000000:ℚ) (13399730230175,13405594711148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (736775275141/411159552000:ℚ) (34640290377559,34842938189323), powerIntervalFromScaled (123043081471/68526592000:ℚ) (34788994682444,34993216162101)⟩,⟨powerIntervalFromScaled (1596792171842441371/1000000000000000000:ℚ) (19871208502502,19891621025351), powerIntervalFromScaled (1641049131953017259/1000000000000000000:ℚ) (20684531482269,20707021405877)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6545092142344,6558068847941), powerIntervalFromScaled (211/256:ℚ) (6611970824532,6624765404189)⟩ ![
    ⟨⟨powerIntervalFromScaled (58303119043/34263296000:ℚ) (31026832848207,31192204718115), powerIntervalFromScaled (70093673239/41115955200:ℚ) (31149692770591,31316300512828)⟩,⟨powerIntervalFromScaled (1227925114955710659/1000000000000000000:ℚ) (13515776014320,13521865618293), powerIntervalFromScaled (158232069435351183/125000000000000000:ℚ) (14132783856110,14140095188604)⟩⟩,
    ⟨⟨powerIntervalFromScaled (695407502863/411159552000:ℚ) (30628642175491,30790024468483), powerIntervalFromScaled (278719504657/164463820800:ℚ) (30759309370429,30921998161879)⟩,⟨powerIntervalFromScaled (1188106047684110659/1000000000000000000:ℚ) (12877580547059,12882450903126), powerIntervalFromScaled (153303290048488683/125000000000000000:ℚ) (13491576692778,13497619227676)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123043081471/68526592000:ℚ) (34788994682444,34993216162101), powerIntervalFromScaled (739741702511/411159552000:ℚ) (34938036966906,35143838717220)⟩,⟨powerIntervalFromScaled (1604141298379410659/1000000000000000000:ℚ) (20005544951953,20026297212083), powerIntervalFromScaled (206076296990251183/125000000000000000:ℚ) (20824522486964,20847374866850)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (211/256:ℚ) (6611970824532,6624765404189), powerIntervalFromScaled (53/64:ℚ) (6679211820244,6691820109276)⟩ ![
    ⟨⟨powerIntervalFromScaled (70093673239/41115955200:ℚ) (31149692770591,31316300512828), powerIntervalFromScaled (87779504533/51394944000:ℚ) (31272810310634,31440658821794)⟩,⟨powerIntervalFromScaled (308162353789038689/250000000000000000:ℚ) (13592144190755,13598382760316), powerIntervalFromScaled (317687636066937723/250000000000000000:ℚ) (14213028105940,14220501332870)⟩⟩,
    ⟨⟨powerIntervalFromScaled (278719504657/164463820800:ℚ) (30759309370429,30921998161879), powerIntervalFromScaled (349095010211/205579776000:ℚ) (30890271710554,31054272592546)⟩,⟨powerIntervalFromScaled (298402768784988689/250000000000000000:ℚ) (12965224902519,12970259944645), powerIntervalFromScaled (308027980335737723/250000000000000000:ℚ) (13583448712132,13589670287589)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739741702511/411159552000:ℚ) (34938036966906,35143838717220), powerIntervalFromScaled (185306229049/102789888000:ℚ) (35087417319141,35294805951515)⟩,⟨powerIntervalFromScaled (402870958696913689/250000000000000000:ℚ) (20140048450381,20161142224945), powerIntervalFromScaled (414041314309962723/250000000000000000:ℚ) (20964695663344,20987912384661)⟩⟩]))

private theorem secondRRRLRLLChecked : secondRRRLRLL.check smallRowParametersB3T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6679211820244,6691820109276), powerIntervalFromScaled (213/256:ℚ) (6746815369390,6759233183410)⟩ ![
    ⟨⟨powerIntervalFromScaled (87779504533/51394944000:ℚ) (31272810310634,31440658821794), powerIntervalFromScaled (117255890023/68526592000:ℚ) (31396185530364,31565279713085)⟩,⟨powerIntervalFromScaled (123735906420343771/100000000000000000:ℚ) (13668411790459,13674799770957), powerIntervalFromScaled (318907483387851091/250000000000000000:ℚ) (14293176871451,14300812477717)⟩⟩,
    ⟨⟨powerIntervalFromScaled (349095010211/205579776000:ℚ) (30890271710554,31054272592546), powerIntervalFromScaled (1399162558403/822319104000:ℚ) (31021529272409,31186847844475)⟩,⟨powerIntervalFromScaled (119910520419543771/100000000000000000:ℚ) (13052884279319,13058084923480), powerIntervalFromScaled (309446686672601091/250000000000000000:ℚ) (13675344367759,13681745961085)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185306229049/102789888000:ℚ) (35087417319141,35294805951515), powerIntervalFromScaled (247569376627/137053184000:ℚ) (35237135827193,35446117961657)⟩,⟨powerIntervalFromScaled (161881976505413771/100000000000000000:ℚ) (20274717232358,20296154289997), powerIntervalFromScaled (415928439602151091/250000000000000000:ℚ) (21105049199634,21128632138847)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (213/256:ℚ) (6746815369390,6759233183410), powerIntervalFromScaled (107/128:ℚ) (6814781710908,6827004845896)⟩ ![
    ⟨⟨powerIntervalFromScaled (117255890023/68526592000:ℚ) (31396185530364,31565279713085), powerIntervalFromScaled (176208661003/102789888000:ℚ) (31519818491713,31690163254665)⟩,⟨powerIntervalFromScaled (155256755446194247/125000000000000000:ℚ) (13744576968102,13751114795146), powerIntervalFromScaled (128049470307575909/100000000000000000:ℚ) (14373228237551,14381026697947)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1399162558403/822319104000:ℚ) (31021529272409,31186847844475), powerIntervalFromScaled (700972537981/411159552000:ℚ) (31153082132405,31319724001517)⟩,⟨powerIntervalFromScaled (150573552221756747/125000000000000000:ℚ) (13140556824451,13145923977597), powerIntervalFromScaled (124345077776095909/100000000000000000:ℚ) (13767261749240,13773844328442)⟩⟩,
    ⟨⟨powerIntervalFromScaled (247569376627/137053184000:ℚ) (35237135827193,35446117961657), powerIntervalFromScaled (372095671783/205579776000:ℚ) (35387192578950,35597774844151)⟩,⟨powerIntervalFromScaled (203268634156556747/125000000000000000:ℚ) (20409549540858,20431331641706), powerIntervalFromScaled (167125586202435909/100000000000000000:ℚ) (21245581292434,21269532317338)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6814781710908,6827004845896), powerIntervalFromScaled (215/256:ℚ) (6883111082774,6895135315147)⟩ ![
    ⟨⟨powerIntervalFromScaled (176208661003/102789888000:ℚ) (31519818491713,31690163254665), powerIntervalFromScaled (353066973943/205579776000:ℚ) (31643709256510,31815309514390)⟩,⟨powerIntervalFromScaled (1246734334817487957/1000000000000000000:ℚ) (13820637888377,13827325987865), powerIntervalFromScaled (321336208170403937/250000000000000000:ℚ) (14453180299206,14461142078444)⟩⟩,
    ⟨⟨powerIntervalFromScaled (700972537981/411159552000:ℚ) (31153082132405,31319724001517), powerIntervalFromScaled (82631034913/48371712000:ℚ) (31284930366818,31452901147377)⟩,⟨powerIntervalFromScaled (1210060698886687957/1000000000000000000:ℚ) (13228240694865,13233775254935), powerIntervalFromScaled (312275998995078937/250000000000000000:ℚ) (13859198956105,13865963479903)⟩⟩,
    ⟨⟨powerIntervalFromScaled (372095671783/205579776000:ℚ) (35387192578950,35597774844151), powerIntervalFromScaled (745674557251/411159552000:ℚ) (35537587662148,35749776695334)⟩,⟨powerIntervalFromScaled (1633471743541187957/1000000000000000000:ℚ) (20544543627145,20566672522846), powerIntervalFromScaled (419697887694003937/250000000000000000:ℚ) (21386290146632,21410611116355)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (215/256:ℚ) (6883111082774,6895135315147), powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688)⟩ ![
    ⟨⟨powerIntervalFromScaled (353066973943/205579776000:ℚ) (31643709256510,31815309514390), powerIntervalFromScaled (2947638549/1713164800:ℚ) (31767857886488,31940718560008)⟩,⟨powerIntervalFromScaled (78212494975003933/62500000000000000:ℚ) (13896592725918,13903431514070), powerIntervalFromScaled (645090151153729397/500000000000000000:ℚ) (14533031161353,14541156714094)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82631034913/48371712000:ℚ) (31284930366818,31452901147377), powerIntervalFromScaled (35187752777/20557977600:ℚ) (31417074051796,31586379365618)⟩,⟨powerIntervalFromScaled (75970126914428933/62500000000000000:ℚ) (13315934057367,13321636913311), powerIntervalFromScaled (627373191434229397/500000000000000000:ℚ) (13951154097734,13958101515579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (745674557251/411159552000:ℚ) (35537587662148,35749776695334), powerIntervalFromScaled (31131573789/17131648000:ℚ) (35688321164374,35902123611380)⟩,⟨powerIntervalFromScaled (102549235010241433/62500000000000000:ℚ) (20679697750714,20702175184426), powerIntervalFromScaled (843160403722329397/500000000000000000:ℚ) (21527173975326,21551866740341)⟩⟩]))

private theorem secondRRRLRLRChecked : secondRRRLRLR.check smallRowParametersB3T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRRLRL : SmallRowFastTree := .split secondRRRLRLL secondRRRLRLR

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB3T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLRLLChecked secondRRRLRLRChecked

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688), powerIntervalFromScaled (109/128:ℚ) (7090279745951,7101681734358)⟩ ![
    ⟨⟨powerIntervalFromScaled (2947638549/1713164800:ℚ) (31767857886488,31940718560008), powerIntervalFromScaled (177507964877/102789888000:ℚ) (32016928988418,32192325279379)⟩,⟨powerIntervalFromScaled (624123120573491349/500000000000000000:ℚ) (13845236915822,13851973749619), powerIntervalFromScaled (1307594574010667079/1000000000000000000:ℚ) (14821760677714,14830483872056)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35187752777/20557977600:ℚ) (31417074051796,31586379365618), powerIntervalFromScaled (706537573099/411159552000:ℚ) (31682248077374,31854239352788)⟩,⟨powerIntervalFromScaled (606583928838891349/500000000000000000:ℚ) (13278110148769,13283740308886), powerIntervalFromScaled (1273785981351567079/1000000000000000000:ℚ) (14262871273379,14270445401913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31131573789/17131648000:ℚ) (35688321164374,35902123611380), powerIntervalFromScaled (375062099153/205579776000:ℚ) (35990803775490,36207853021934)⟩,⟨powerIntervalFromScaled (820146284467791349/500000000000000000:ℚ) (20670540819108,20692994596838), powerIntervalFromScaled (1709147348266167079/1000000000000000000:ℚ) (21956088639787,21981921791545)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7090279745951,7101681734358), powerIntervalFromScaled (55/64:ℚ) (7230211660126,7241177345678)⟩ ![
    ⟨⟨powerIntervalFromScaled (177507964877/102789888000:ℚ) (32016928988418,32192325279379), powerIntervalFromScaled (89078808407/51394944000:ℚ) (32267032289388,32444983952629)⟩,⟨powerIntervalFromScaled (628711285373518809/500000000000000000:ℚ) (13994836140882,14001870758556), powerIntervalFromScaled (1317244638591751681/1000000000000000000:ℚ) (14982536231578,14991595878868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (706537573099/411159552000:ℚ) (31682248077374,31854239352788), powerIntervalFromScaled (354660045329/205579776000:ℚ) (31948604815697,32123304628696)⟩,⟨powerIntervalFromScaled (611977239821318809/500000000000000000:ℚ) (13451696892764,13457662001087), powerIntervalFromScaled (1285076706198451681/1000000000000000000:ℚ) (14448756675440,14456709401148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (375062099153/205579776000:ℚ) (35990803775490,36207853021934), powerIntervalFromScaled (188272656419/102789888000:ℚ) (36294641109955,36514963841923)⟩,⟨powerIntervalFromScaled (827405024727118809/500000000000000000:ℚ) (20939529117976,20962680322063), powerIntervalFromScaled (1724242627521151681/1000000000000000000:ℚ) (22241207777742,22267805962480)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7230211660126,7241177345678), powerIntervalFromScaled (111/128:ℚ) (7371601327172,7382113351723)⟩ ![
    ⟨⟨powerIntervalFromScaled (89078808407/51394944000:ℚ) (32267032289388,32444983952629), powerIntervalFromScaled (59602422917/34263296000:ℚ) (32518168279717,32698695117911)⟩,⟨powerIntervalFromScaled (1266539688378349013/1000000000000000000:ℚ) (14143976148482,14151310020782), powerIntervalFromScaled (663417886545175553/500000000000000000:ℚ) (15142876277450,15152274040864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (354660045329/205579776000:ℚ) (31948604815697,32123304628696), powerIntervalFromScaled (712102608217/411159552000:ℚ) (32216144871246,32393575856763)⟩,⟨powerIntervalFromScaled (1234696941009249013/1000000000000000000:ℚ) (13625284925762,13631588340646), powerIntervalFromScaled (648161923487775553/500000000000000000:ℚ) (14634684862809,14643019857098)⟩⟩,
    ⟨⟨powerIntervalFromScaled (188272656419/102789888000:ℚ) (36294641109955,36514963841923), powerIntervalFromScaled (126009508841/68526592000:ℚ) (36599833863035,36823456834858)⟩,⟨powerIntervalFromScaled (1669300570435049013/1000000000000000000:ℚ) (21209119809786,21232975199482), powerIntervalFromScaled (869655972392525553/500000000000000000:ℚ) (22527002357699,22554372887002)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7371601327172,7382113351723), powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105)⟩ ![
    ⟨⟨powerIntervalFromScaled (59602422917/34263296000:ℚ) (32518168279717,32698695117911), powerIntervalFromScaled (11216057543/6424368000:ℚ) (32770337448174,32953459311694)⟩,⟨powerIntervalFromScaled (255119490372069451/200000000000000000:ℚ) (14292642853337,14300277375464), powerIntervalFromScaled (334091955276385183/250000000000000000:ℚ) (15302766067013,15312503530254)⟩⟩,
    ⟨⟨powerIntervalFromScaled (712102608217/411159552000:ℚ) (32216144871246,32393575856763), powerIntervalFromScaled (44680320361/25697472000:ℚ) (32484868846443,32665053698174)⟩,⟨powerIntervalFromScaled (249079022202649451/200000000000000000:ℚ) (13798860080091,13805505089259), powerIntervalFromScaled (326881814938385183/250000000000000000:ℚ) (14820641125392,14829361985989)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126009508841/68526592000:ℚ) (36599833863035,36823456834858), powerIntervalFromScaled (23719483763/12848736000:ℚ) (36906382727615,37133332761666)⟩,⟨powerIntervalFromScaled (336752802038429451/200000000000000000:ℚ) (21479299385166,21503865652666), powerIntervalFromScaled (438588791525685183/250000000000000000:ℚ) (22813458430211,22841608546607)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB3T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB3T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB3T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105), powerIntervalFromScaled (113/128:ℚ) (7658761298139,7668313317195)⟩ ![
    ⟨⟨powerIntervalFromScaled (11216057543/6424368000:ℚ) (32770337448174,32953459311694), powerIntervalFromScaled (1440852581/822319104:ℚ) (33023540281983,33209277068771)⟩,⟨powerIntervalFromScaled (256919144070127409/200000000000000000:ℚ) (14440822320663,14448758812752), powerIntervalFromScaled (1345840627704623051/1000000000000000000:ℚ) (15462191002818,15472269670580)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44680320361/25697472000:ℚ) (32484868846443,32665053698174), powerIntervalFromScaled (143533528667/82231910400:ℚ) (32754777341667,32937738811897)⟩,⟨powerIntervalFromScaled (251209772035507409/200000000000000000:ℚ) (13972408334912,13979398155754), powerIntervalFromScaled (1318686802017223051/1000000000000000000:ℚ) (15006610899577,15015721150816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23719483763/12848736000:ℚ) (36906382727615,37133332761666), powerIntervalFromScaled (380994953893/205579776000:ℚ) (37214288394218,37444592380711)⟩,⟨powerIntervalFromScaled (339640049658947409/200000000000000000:ℚ) (21750054456935,21775338227552), powerIntervalFromScaled (1769372158898623051/1000000000000000000:ℚ) (23100562167828,23129499044949)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7658761298139,7668313317195), powerIntervalFromScaled (57/64:ℚ) (7804535255767,7813580628348)⟩ ![
    ⟨⟨powerIntervalFromScaled (1440852581/822319104:ℚ) (33023540281983,33209277068771), powerIntervalFromScaled (30126037427/17131648000:ℚ) (33277777266838,33466148922275)⟩,⟨powerIntervalFromScaled (323383588580031097/250000000000000000:ℚ) (14588500763999,14596740471599), powerIntervalFromScaled (1355254039397663109/1000000000000000000:ℚ) (15621136636152,15631557934594)⟩⟩,
    ⟨⟨powerIntervalFromScaled (143533528667/82231910400:ℚ) (32754777341667,32937738811897), powerIntervalFromScaled (360225080447/205579776000:ℚ) (33025870955266,33211631854696)⟩,⟨powerIntervalFromScaled (316664515072131097/250000000000000000:ℚ) (14145915813466,14153253593346), powerIntervalFromScaled (1329802332639763109/1000000000000000000:ℚ) (15192579765542,15202082858653)⟩⟩,
    ⟨⟨powerIntervalFromScaled (380994953893/205579776000:ℚ) (37214288394218,37444592380711), powerIntervalFromScaled (63746361263/34263296000:ℚ) (37523551551024,37757236447814)⟩,⟨powerIntervalFromScaled (428152291385906097/250000000000000000:ℚ) (22021371757763,22047379590103), powerIntervalFromScaled (1784362791951563109/1000000000000000000:ℚ) (23388299862813,23418030605548)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7804535255767,7813580628348), powerIntervalFromScaled (115/128:ℚ) (7951774274145,7960295038115)⟩ ![
    ⟨⟨powerIntervalFromScaled (30126037427/17131648000:ℚ) (33277777266838,33466148922275), powerIntervalFromScaled (181405876499/102789888000:ℚ) (33533048886909,33724075403688)⟩,⟨powerIntervalFromScaled (260482643106121913/200000000000000000:ℚ) (14735664543123,14744208637684), powerIntervalFromScaled (1364607904111211177/1000000000000000000:ℚ) (15779588664965,15790353942175)⟩⟩,
    ⟨⟨powerIntervalFromScaled (360225080447/205579776000:ℚ) (33025870955266,33211631854696), powerIntervalFromScaled (723232678453/411159552000:ℚ) (33298150283574,33486733481151)⟩,⟨powerIntervalFromScaled (255444516874681913/200000000000000000:ℚ) (14319368780426,14327057596985), powerIntervalFromScaled (1340873711857511177/1000000000000000000:ℚ) (15378533444651,15388432758052)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63746361263/34263296000:ℚ) (37523551551024,37757236447814), powerIntervalFromScaled (383961381263/205579776000:ℚ) (37834172883888,38071265716268)⟩,⟨powerIntervalFromScaled (345398128789841913/200000000000000000:ℚ) (22293238137924,22319976524060), powerIntervalFromScaled (1799326935369211177/1000000000000000000:ℚ) (23676657924901,23707189569553)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7951774274145,7960295038115), powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450)⟩ ![
    ⟨⟨powerIntervalFromScaled (181405876499/102789888000:ℚ) (33533048886909,33724075403688), powerIntervalFromScaled (45513882109/25697472000:ℚ) (33789355624856,33983057042849)⟩,⟨powerIntervalFromScaled (26224643340240879/20000000000000000:ℚ) (14882300162021,14891149741373), powerIntervalFromScaled (274780414232768499/200000000000000000:ℚ) (15937532931865,15948643458338)⟩⟩,
    ⟨⟨powerIntervalFromScaled (723232678453/411159552000:ℚ) (33298150283574,33486733481151), powerIntervalFromScaled (10676694059/6046464000:ℚ) (33571615920925,33763044343671)⟩,⟨powerIntervalFromScaled (25754846133570879/20000000000000000:ℚ) (14492753639335,14500796500801), powerIntervalFromScaled (270380160249208499/200000000000000000:ℚ) (15564457796945,15574756636533)⟩⟩,
    ⟨⟨powerIntervalFromScaled (383961381263/205579776000:ℚ) (37834172883888,38071265716268), powerIntervalFromScaled (96361148737/51394944000:ℚ) (38146153076351,38386680936859)⟩,⟨powerIntervalFromScaled (34826891334198879/20000000000000000:ℚ) (22565640563110,22593115928763), powerIntervalFromScaled (362852892112968499/200000000000000000:ℚ) (23965622879151,23996962393600)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB3T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450), powerIntervalFromScaled (117/128:ℚ) (8250654649666,8258071716919)⟩ ![
    ⟨⟨powerIntervalFromScaled (45513882109/25697472000:ℚ) (33789355624856,33983057042849), powerIntervalFromScaled (60901726791/34263296000:ℚ) (34046697961837,34243094367971)⟩,⟨powerIntervalFromScaled (1319991073040361289/1000000000000000000:ℚ) (15028394266910,15037550355751), powerIntervalFromScaled (1383136391242033171/1000000000000000000:ℚ) (16094955422179,16106412391285)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10676694059/6046464000:ℚ) (33571615920925,33763044343671), powerIntervalFromScaled (728797713571/411159552000:ℚ) (33846268459664,34040565092507)⟩,⟨powerIntervalFromScaled (1298217102647261289/1000000000000000000:ℚ) (14666056930120,14674456775614), powerIntervalFromScaled (1362883463695633171/1000000000000000000:ℚ) (15750338818689,15761040418135)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96361148737/51394944000:ℚ) (38146153076351,38386680936859), powerIntervalFromScaled (128975936211/68526592000:ℚ) (38459492809665,38703482857881)⟩,⟨powerIntervalFromScaled (1755670818189861289/1000000000000000000:ℚ) (22838566112291,22866784817002), powerIntervalFromScaled (1829175240233033171/1000000000000000000:ℚ) (24255181363847,24287335647705)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8250654649666,8258071716919), powerIntervalFromScaled (59/64:ℚ) (8402299551891,8409137236896)⟩ ![
    ⟨⟨powerIntervalFromScaled (60901726791/34263296000:ℚ) (34046697961837,34243094367971), powerIntervalFromScaled (18335483231/10278988800:ℚ) (34305076377519,34504187905646)⟩,⟨powerIntervalFromScaled (10380389055595117/7812500000000000:ℚ) (15173933644337,15183397194715), powerIntervalFromScaled (696155358188207423/500000000000000000:ℚ) (16251842262059,16263646790520)⟩⟩,
    ⟨⟨powerIntervalFromScaled (728797713571/411159552000:ℚ) (33846268459664,34040565092507), powerIntervalFromScaled (73158023113/41115955200:ℚ) (34122108490168,34319296375774)⟩,⟨powerIntervalFromScaled (40895214028089843/31250000000000000:ℚ) (14839265326690,14848025026533), powerIntervalFromScaled (686910781694607423/500000000000000000:ℚ) (15936162640037,15947270161079)⟩⟩,
    ⟨⟨powerIntervalFromScaled (128975936211/68526592000:ℚ) (38459492809665,38703482857881), powerIntervalFromScaled (194205511159/102789888000:ℚ) (38774192762802,39021672225160)⟩,⟨powerIntervalFromScaled (6913942515230371/3906250000000000:ℚ) (23112001975670,23140970312982), powerIntervalFromScaled (922029574163907423/500000000000000000:ℚ) (24545320128477,24578296013250)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8402299551891,8409137236896), powerIntervalFromScaled (119/128:ℚ) (8555416605454,8561656357757)⟩ ![
    ⟨⟨powerIntervalFromScaled (18335483231/10278988800:ℚ) (34305076377519,34504187905646), powerIntervalFromScaled (10823793191/6046464000:ℚ) (34564491350086,34766338180860)⟩,⟨powerIntervalFromScaled (1337328211944000867/1000000000000000000:ℚ) (15318905219323,15328677111125), powerIntervalFromScaled (1401424899918803821/1000000000000000000:ℚ) (16408179716654,16420332845017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73158023113/41115955200:ℚ) (34122108490168,34319296375774), powerIntervalFromScaled (734362748689/411159552000:ℚ) (34399136600854,34599238839462)⟩,⟨powerIntervalFromScaled (1319031423208900867/1000000000000000000:ℚ) (15012365634622,15021487990647), powerIntervalFromScaled (1384714965779003821/1000000000000000000:ℚ) (16121915522734,16133432055472)⟩⟩,
    ⟨⟨powerIntervalFromScaled (194205511159/102789888000:ℚ) (38774192762802,39021672225160), powerIntervalFromScaled (22934955059/12092928000:ℚ) (39090253612473,39341249782061)⟩,⟨powerIntervalFromScaled (1784239850472300867/1000000000000000000:ℚ) (23385935452678,23415659650310), powerIntervalFromScaled (1858916060038903821/1000000000000000000:ℚ) (24836026031736,24869830280982)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8555416605454,8561656357757), powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072)⟩ ![
    ⟨⟨powerIntervalFromScaled (10823793191/6046464000:ℚ) (34564491350086,34766338180860), powerIntervalFromScaled (7693922341/4282912000:ℚ) (34824943356253,35029545716999)⟩,⟨powerIntervalFromScaled (21029784053303213/15625000000000000:ℚ) (15463296053559,15473377094999), powerIntervalFromScaled (705239398259728937/500000000000000000:ℚ) (16563954188327,16576456881441)⟩⟩,
    ⟨⟨powerIntervalFromScaled (734362748689/411159552000:ℚ) (34399136600854,34599238839462), powerIntervalFromScaled (92143158281/51394944000:ℚ) (34677353378196,34880393127448)⟩,⟨powerIntervalFromScaled (20771417257628213/15625000000000000:ℚ) (15185344788900,15194832534760), powerIntervalFromScaled (697781768782178937/500000000000000000:ℚ) (16307583857899,16319512421092)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22934955059/12092928000:ℚ) (39090253612473,39341249782061), powerIntervalFromScaled (16307393737/8565824000:ℚ) (39407676033148,39662216269518)⟩,⟨powerIntervalFromScaled (56202575176565801/31250000000000000:ℚ) (23660353950026,23690840170053), powerIntervalFromScaled (936872925885678937/500000000000000000:ℚ) (25127286039636,25161925349131)⟩⟩]))

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB3T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB3T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072), powerIntervalFromScaled (121/128:ℚ) (8866074115283,8871061772785)⟩ ![
    ⟨⟨powerIntervalFromScaled (7693922341/4282912000:ℚ) (34824943356253,35029545716999), powerIntervalFromScaled (185303788121/102789888000:ℚ) (35086432871270,35293811035866)⟩,⟨powerIntervalFromScaled (270884714114021667/200000000000000000:ℚ) (15607093343680,15617484271783), powerIntervalFromScaled (1419472262106335229/1000000000000000000:ℚ) (16719152214948,16732005362441)⟩⟩,
    ⟨⟨powerIntervalFromScaled (92143158281/51394944000:ℚ) (34677353378196,34880393127448), powerIntervalFromScaled (739927783807/411159552000:ℚ) (34956759406737,35162759881519)⟩,⟨powerIntervalFromScaled (267932914552881667/200000000000000000:ℚ) (15358189851749,15368045653228), powerIntervalFromScaled (1406367146671635229/1000000000000000000:ℚ) (16493154163908,16505497705272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16307393737/8565824000:ℚ) (39407676033148,39662216269518), powerIntervalFromScaled (392860663373/205579776000:ℚ) (39726460697066,39984572426041)⟩,⟨powerIntervalFromScaled (362539367651921667/200000000000000000:ℚ) (23935244979840,23966499318871), powerIntervalFromScaled (1888548401123835229/1000000000000000000:ℚ) (25419087223635,25454568221531)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8866074115283,8871061772785), powerIntervalFromScaled (61/64:ℚ) (9023618014760,9027951223400)⟩ ![
    ⟨⟨powerIntervalFromScaled (185303788121/102789888000:ℚ) (35086432871270,35293811035866), powerIntervalFromScaled (92976720029/51394944000:ℚ) (35348960368935,35559134657684)⟩,⟨powerIntervalFromScaled (6814401278077027/5000000000000000:ℚ) (15750284419549,15760985900642), powerIntervalFromScaled (1428405153862051373/1000000000000000000:ℚ) (16873760468188,16886964884947)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739927783807/411159552000:ℚ) (34956759406737,35162759881519), powerIntervalFromScaled (371355150683/205579776000:ℚ) (35237355269104,35446339741378)⟩,⟨powerIntervalFromScaled (6749564545810527/5000000000000000:ℚ) (15530888010507,15541114465832), powerIntervalFromScaled (1417125662231451373/1000000000000000000:ℚ) (16678613084281,16691374480789)⟩⟩,
    ⟨⟨powerIntervalFromScaled (392860663373/205579776000:ℚ) (39726460697066,39984572426041), powerIntervalFromScaled (197171938529/102789888000:ℚ) (40046608274252,40308318987739)⟩,⟨powerIntervalFromScaled (9134415190975027/5000000000000000:ℚ) (24210596157809,24242624647166), powerIntervalFromScaled (1903323586867551373/1000000000000000000:ℚ) (25711416758822,25747746005809)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9023618014760,9027951223400), powerIntervalFromScaled (123/128:ℚ) (9182640952376,9186300588154)⟩ ![
    ⟨⟨powerIntervalFromScaled (92976720029/51394944000:ℚ) (35348960368935,35559134657684), powerIntervalFromScaled (12440206133/6852659200:ℚ) (35612526321606,35825517101113)⟩,⟨powerIntervalFromScaled (685638052933980787/500000000000000000:ℚ) (15892856742625,15903869372829), powerIntervalFromScaled (35931933255120739/25000000000000000:ℚ) (17027765751925,17041322178574)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371355150683/205579776000:ℚ) (35237355269104,35446339741378), powerIntervalFromScaled (29819712757/16446382080:ℚ) (35519141546022,35731133344664)⟩,⟨powerIntervalFromScaled (680057797942430787/500000000000000000:ℚ) (15703426575593,15714026215746), powerIntervalFromScaled (35695973863998239/25000000000000000:ℚ) (16863947385700,16877129443878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (197171938529/102789888000:ℚ) (40046608274252,40308318987739), powerIntervalFromScaled (131942363581/68526592000:ℚ) (40368119432536,40633456688332)⟩,⟨powerIntervalFromScaled (920520448199830787/500000000000000000:ℚ) (24486395201413,24519203807309), powerIntervalFromScaled (47951782223168239/25000000000000000:ℚ) (26004261922170,26041445911643)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9182640952376,9186300588154), powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189)⟩ ![
    ⟨⟨powerIntervalFromScaled (12440206133/6852659200:ℚ) (35612526321606,35825517101113), powerIntervalFromScaled (46813185983/25697472000:ℚ) (35877131200204,36092958883254)⟩,⟨powerIntervalFromScaled (1379610993755613659/1000000000000000000:ℚ) (16034797904374,16046122210088), powerIntervalFromScaled (180761081345863857/125000000000000000:ℚ) (17181155000640,17195064104020)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29819712757/16446382080:ℚ) (35519141546022,35731133344664), powerIntervalFromScaled (187068834121/102789888000:ℚ) (35802118816324,36017141326967)⟩,⟨powerIntervalFromScaled (1370272516197213659/1000000000000000000:ℚ) (15875792978518,15886768267550), powerIntervalFromScaled (179813361892276357/125000000000000000:ℚ) (17049143956045,17062749412276)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131942363581/68526592000:ℚ) (40368119432536,40633456688332), powerIntervalFromScaled (99327576107/51394944000:ℚ) (40690994837567,40959986259174)⟩,⟨powerIntervalFromScaled (1855170304848613659/1000000000000000000:ℚ) (24762629928203,24796224551922), powerIntervalFromScaled (241598923544863857/125000000000000000:ℚ) (26297610090830,26335655249047)⟩⟩]))

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB3T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189), powerIntervalFromScaled (125/128:ℚ) (9505130695527,9507385249722)⟩ ![
    ⟨⟨powerIntervalFromScaled (46813185983/25697472000:ℚ) (35877131200204,36092958883254), powerIntervalFromScaled (187902395869/102789888000:ℚ) (36142775474227,36361460519665)⟩,⟨powerIntervalFromScaled (693942396397249891/500000000000000000:ℚ) (16176095624699,16187732063095), powerIntervalFromScaled (1454838976375404643/1000000000000000000:ℚ) (17333915277892,17348177651542)⟩⟩,
    ⟨⟨powerIntervalFromScaled (187068834121/102789888000:ℚ) (35802118816324,36017141326967), powerIntervalFromScaled (751057854043/411159552000:ℚ) (36086287656969,36304364321837)⟩,⟨powerIntervalFromScaled (690191777203249891/500000000000000000:ℚ) (16047974769959,16059328105299), powerIntervalFromScaled (1449129356592604643/1000000000000000000:ℚ) (17234189802491,17248221323314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99327576107/51394944000:ℚ) (40690994837567,40959986259174), powerIntervalFromScaled (398793518113/205579776000:ℚ) (41015235152824,41287908429264)⟩,⟨powerIntervalFromScaled (934635578265399891/500000000000000000:ℚ) (25039288254114,25073674732189), powerIntervalFromScaled (1947483767335304643/1000000000000000000:ℚ) (26591448740460,26630361426711)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9505130695527,9507385249722), powerIntervalFromScaled (63/64:ℚ) (9668600848526,9670123614207)⟩ ![
    ⟨⟨powerIntervalFromScaled (187902395869/102789888000:ℚ) (36142775474227,36361460519665), powerIntervalFromScaled (31425341301/17131648000:ℚ) (36409459611758,36631022524365)⟩,⟨powerIntervalFromScaled (1396097377572190817/1000000000000000000:ℚ) (16316737750449,16328686709962), powerIntervalFromScaled (1463528169032615737/1000000000000000000:ℚ) (17486033774822,17500649939462)⟩⟩,
    ⟨⟨powerIntervalFromScaled (751057854043/411159552000:ℚ) (36086287656969,36304364321837), powerIntervalFromScaled (376920185801/205579776000:ℚ) (36371648643050,36592802960801)⟩,⟨powerIntervalFromScaled (1390448595846390817/1000000000000000000:ℚ) (16219959617899,16231693330672), powerIntervalFromScaled (1459706212676215737/1000000000000000000:ℚ) (17419072049680,17433532232091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (398793518113/205579776000:ℚ) (41015235152824,41287908429264), powerIntervalFromScaled (66712788633/34263296000:ℚ) (41340841039638,41617223925265)⟩,⟨powerIntervalFromScaled (1883343345431890817/1000000000000000000:ℚ) (25316358191827,25351542296221), powerIntervalFromScaled (1962148309122615737/1000000000000000000:ℚ) (26885765443620,26925551950387)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9668600848526,9670123614207), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (31425341301/17131648000:ℚ) (36409459611758,36631022524365), powerIntervalFromScaled (296642737/160609200:ℚ) (36945949342658,37173329687097)⟩,⟨powerIntervalFromScaled (692782980587787231/500000000000000000:ℚ) (16136455431772,16148004115947), powerIntervalFromScaled (749662259811135753/500000000000000000:ℚ) (18117149550999,18133254532219)⟩⟩,
    ⟨⟨powerIntervalFromScaled (376920185801/205579776000:ℚ) (36371648643050,36592802960801), powerIntervalFromScaled (296642737/160609200:ℚ) (36945949342658,37173329687097)⟩,⟨powerIntervalFromScaled (690892432152387231/500000000000000000:ℚ) (16071884435383,16083290486904), powerIntervalFromScaled (749662259811135753/500000000000000000:ℚ) (18117149550999,18133254532219)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66712788633/34263296000:ℚ) (41340841039638,41617223925265), powerIntervalFromScaled (3150337181/1606092000:ℚ) (41996152162587,42280037790062)⟩,⟨powerIntervalFromScaled (939352051981787231/500000000000000000:ℚ) (25224908036375,25259828369762), powerIntervalFromScaled (1004997664959385753/500000000000000000:ℚ) (27853192296755,27895884839137)⟩⟩])

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB3T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB3T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB3T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB3T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB3T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB3T3Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB3T3Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB3T3Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB3T3Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB3T3Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB3T3Pack4Fast.wy smallRowParametersB3T3Pack4Fast.wz smallRowParametersB3T3Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB3T4Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(313/100:ℚ), (157/50:ℚ)⟩ : RatInterval),⟨![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)],![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(5618447273129/8000000000000:ℚ),(5178191273129/8000000000000:ℚ),(63017/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (96806782385,98927592614), powerIntervalFromScaled (747574441/6424368000:ℚ) (100199010783,102377658770)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (264148636523353021/500000000000000000:ℚ) (3915383594829,3920868524613)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/3212184000:ℚ) (327027211726,332295980716)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (259202256892653021/500000000000000000:ℚ) (3808118484323,3813611300825)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (434129093374,440539807955)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (259202256892653021/500000000000000000:ℚ) (3808118484323,3813611300825)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/6424368000:ℚ) (100199010783,102377658770), powerIntervalFromScaled (2978362567/12848736000:ℚ) (437875574707,444323771453)⟩,⟨powerIntervalFromScaled (94443361570650311/200000000000000000:ℚ) (3320138510873,3325608231416), powerIntervalFromScaled (44076157743514149/62500000000000000:ℚ) (5985689521132,5990277491242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/3212184000:ℚ) (327027211726,332295980716), powerIntervalFromScaled (649651937/2141456000:ℚ) (778787883196,788132923445)⟩,⟨powerIntervalFromScaled (87567178530810311/200000000000000000:ℚ) (2971070375188,2976458608418), powerIntervalFromScaled (42658481487620399/62500000000000000:ℚ) (5704925316759,5709707587899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (434129093374,440539807955), powerIntervalFromScaled (296642737/856582400:ℚ) (1033842033748,1044863455735)⟩,⟨powerIntervalFromScaled (82432567885010311/200000000000000000:ℚ) (2718629189964,2723920676222), powerIntervalFromScaled (41989094727320399/62500000000000000:ℚ) (5573862572007,5578728546170)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/12848736000:ℚ) (437875574707,444323771453), powerIntervalFromScaled (371798021/1070728000:ℚ) (1039785449918,1050842083347)⟩,⟨powerIntervalFromScaled (152052779131101073/250000000000000000:ℚ) (4815833030453,4821089269202), powerIntervalFromScaled (828052373464612221/1000000000000000000:ℚ) (7578570462763,7581708131416)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/2141456000:ℚ) (778787883196,788132923445), powerIntervalFromScaled (649651937/1606092000:ℚ) (1441411830534,1454517594601)⟩,⟨powerIntervalFromScaled (141960891349751073/250000000000000000:ℚ) (4353545885447,4358954253138), powerIntervalFromScaled (793961142615712221/1000000000000000000:ℚ) (7124536922680,7128144036543)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (1033842033748,1044863455735), powerIntervalFromScaled (296642737/642436800:ℚ) (1913476275762,1928319747993)⟩,⟨powerIntervalFromScaled (130115837514951073/250000000000000000:ℚ) (3830363495726,3835855043213), powerIntervalFromScaled (768455727560512221/1000000000000000000:ℚ) (6790766262505,6794691094034)⟩⟩]))

private theorem firstLLChecked : firstLL.check smallRowParametersB3T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (15/32:ℚ) (1976124673794,1991154354867)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1039785449918,1050842083347), powerIntervalFromScaled (19329518693/51394944000:ℚ) (1233511992085,1245633758071)⟩,⟨powerIntervalFromScaled (29819879086617313/40000000000000000:ℚ) (6494733371062,6498919552342), powerIntervalFromScaled (400432925834562207/500000000000000000:ℚ) (7215769897667,7219286060589)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1441411830534,1454517594601), powerIntervalFromScaled (649651937/1511616000:ℚ) (1641088533883,1655006175125)⟩,⟨powerIntervalFromScaled (28182389418401313/40000000000000000:ℚ) (5977474552396,5982068491244), powerIntervalFromScaled (380351606803762207/500000000000000000:ℚ) (6690333439783,6694349137967)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1913476275762,1928319747993), powerIntervalFromScaled (296642737/604646400:ℚ) (2178547386313,2194116525224)⟩,⟨powerIntervalFromScaled (26025948018005313/40000000000000000:ℚ) (5317602217129,5322618464007), powerIntervalFromScaled (356748384542362207/500000000000000000:ℚ) (6089224260183,6093735570961)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1976124673794,1991154354867), powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066)⟩ ![
    ⟨⟨powerIntervalFromScaled (19329518693/51394944000:ℚ) (1233511992085,1245633758071), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1444956003357,1458077259574)⟩,⟨powerIntervalFromScaled (757341788598603277/1000000000000000000:ℚ) (6646935451448,6650989720129), powerIntervalFromScaled (812081530414389741/1000000000000000000:ℚ) (7364752329643,7368116281853)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1511616000:ℚ) (1641088533883,1655006175125), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1854618041755,1869277815762)⟩,⟨powerIntervalFromScaled (716221732979803277/1000000000000000000:ℚ) (6123428847960,6127914253596), powerIntervalFromScaled (771323876234589741/1000000000000000000:ℚ) (6828043730817,6831934269990)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2178547386313,2194116525224), powerIntervalFromScaled (889928211/1713164800:ℚ) (2462008114770,2478186128513)⟩,⟨powerIntervalFromScaled (655330901704703277/1000000000000000000:ℚ) (5373929159234,5378913925386), powerIntervalFromScaled (717577990991589741/1000000000000000000:ℚ) (6140475817063,6144948205505)⟩⟩])

private theorem firstLRLLLChecked : firstLRLLL.check smallRowParametersB3T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def firstLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066), powerIntervalFromScaled (27/64:ℚ) (1577223760431,1590894839445)⟩ ![
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1444956003357,1458077259574), powerIntervalFromScaled (43108678441/102789888000:ℚ) (1557380156661,1570972177804)⟩,⟨powerIntervalFromScaled (388369787317990123/500000000000000000:ℚ) (6898609332765,6902434127256), powerIntervalFromScaled (805332453424256561/1000000000000000000:ℚ) (7274985004338,7278441213140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1854618041755,1869277815762), powerIntervalFromScaled (24037121669/51394944000:ℚ) (1966612603678,1981614618955)⟩,⟨powerIntervalFromScaled (367837665260440123/500000000000000000:ℚ) (6369385740618,6373676569916), powerIntervalFromScaled (764366249584456561/1000000000000000000:ℚ) (6737728016075,6741701112156)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2462008114770,2478186128513), powerIntervalFromScaled (10975781269/20557977600:ℚ) (2610681056614,2627116108341)⟩,⟨powerIntervalFromScaled (335562590791140123/500000000000000000:ℚ) (5565326394530,5570197661977), powerIntervalFromScaled (703627242282956561/1000000000000000000:ℚ) (5965852700629,5970455054777)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1577223760431,1590894839445), powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626)⟩ ![
    ⟨⟨powerIntervalFromScaled (43108678441/102789888000:ℚ) (1557380156661,1570972177804), powerIntervalFromScaled (437175413/1007744000:ℚ) (1674301964886,1688343195447)⟩,⟨powerIntervalFromScaled (155890412061185359/200000000000000000:ℚ) (6934039561312,6937830939430), powerIntervalFromScaled (807890155055835819/1000000000000000000:ℚ) (7308962783849,7312384265870)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24037121669/51394944000:ℚ) (1966612603678,1981614618955), powerIntervalFromScaled (12343386803/25697472000:ℚ) (2082111703907,2097435363263)⟩,⟨powerIntervalFromScaled (147708568704865359/200000000000000000:ℚ) (6405901337363,6410162057819), powerIntervalFromScaled (766966910354135819/1000000000000000000:ℚ) (6771441755757,6775384244301)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/20557977600:ℚ) (2610681056614,2627116108341), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2764006278094,2780664906448)⟩,⟨powerIntervalFromScaled (134043977841165359/200000000000000000:ℚ) (5554298232714,5559176309799), powerIntervalFromScaled (702560065060535819/1000000000000000000:ℚ) (5952561124846,5957173061921)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626), powerIntervalFromScaled (25/64:ℚ) (1337723862777,1350357851364)⟩ ![
    ⟨⟨powerIntervalFromScaled (437175413/1007744000:ℚ) (1674301964886,1688343195447), powerIntervalFromScaled (46075105811/102789888000:ℚ) (1795742782421,1810210043240)⟩,⟨powerIntervalFromScaled (390561321679812803/500000000000000000:ℚ) (6955889391942,6959660027480), powerIntervalFromScaled (809406021229900487/1000000000000000000:ℚ) (7329124161807,7332524926582)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/25697472000:ℚ) (2082111703907,2097435363263), powerIntervalFromScaled (8445475181/17131648000:ℚ) (2201128452623,2216752149275)⟩,⟨powerIntervalFromScaled (370234216378062803/500000000000000000:ℚ) (6430459650635,6434699946855), powerIntervalFromScaled (768625047327800487/1000000000000000000:ℚ) (6792965108379,6796887925595)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2764006278094,2780664906448), powerIntervalFromScaled (3856355581/6852659200:ℚ) (2922001182993,2938848565132)⟩,⟨powerIntervalFromScaled (334129395585212803/500000000000000000:ℚ) (5530432357659,5535325059439), powerIntervalFromScaled (700435589909100487/1000000000000000000:ℚ) (5926129233477,5930760095678)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1337723862777,1350357851364), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (46075105811/102789888000:ℚ) (1795742782421,1810210043240), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1921723361097,1936591888799)⟩,⟨powerIntervalFromScaled (195438076644908271/250000000000000000:ℚ) (6964130557906,6967893343299), powerIntervalFromScaled (809881159308927763/1000000000000000000:ℚ) (7335447261870,7338841512162)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/17131648000:ℚ) (2201128452623,2216752149275), powerIntervalFromScaled (649651937/1284873600:ℚ) (2323675666523,2339576803586)⟩,⟨powerIntervalFromScaled (185363453775233271/250000000000000000:ℚ) (6443038490640,6447268271290), powerIntervalFromScaled (769342592288727763/1000000000000000000:ℚ) (6802285922559,6806200189410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/6852659200:ℚ) (2922001182993,2938848565132), powerIntervalFromScaled (296642737/513949440:ℚ) (3084682785497,3101682763445)⟩,⟨powerIntervalFromScaled (166310804778758271/250000000000000000:ℚ) (5493798032821,5498712884427), powerIntervalFromScaled (697255319251727763/1000000000000000000:ℚ) (5886631858996,5891290673139)⟩⟩]))

private theorem firstLRLLRChecked : firstLRLLR.check smallRowParametersB3T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split firstLRLLL firstLRLLR

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB3T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split firstLRLLLChecked firstLRLLRChecked

private def firstLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (23/64:ℚ) (1119109093675,1130620735518)⟩ ![
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1921723361097,1936591888799), powerIntervalFromScaled (16347177727/34263296000:ℚ) (2052263885806,2067507370074)⟩,⟨powerIntervalFromScaled (390671092230978549/500000000000000000:ℚ) (6958762438510,6962530338973), powerIntervalFromScaled (32372674020226557/40000000000000000:ℚ) (7327937679013,7331339665276)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2323675666523,2339576803586), powerIntervalFromScaled (26635729417/51394944000:ℚ) (2449765882676,2465920891793)⟩,⟨powerIntervalFromScaled (370750416145028549/500000000000000000:ℚ) (6443638882066,6447868159889), powerIntervalFromScaled (30764864798522557/40000000000000000:ℚ) (6799415086166,6803331988585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3084682785497,3101682763445), powerIntervalFromScaled (12162352217/20557977600:ℚ) (3252067728580,3269182834421)⟩,⟨powerIntervalFromScaled (330587319013628549/500000000000000000:ℚ) (5444494809057,5449438894548), powerIntervalFromScaled (27720836322626557/40000000000000000:ℚ) (5834173757125,5838869083679)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1119109093675,1130620735518), powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076)⟩ ![
    ⟨⟨powerIntervalFromScaled (16347177727/34263296000:ℚ) (2052263885806,2067507370074), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2187384006973,2202974625845)⟩,⟨powerIntervalFromScaled (389946783845935329/500000000000000000:ℚ) (6939811973696,6943597881889), powerIntervalFromScaled (1615429110595499/2000000000000000:ℚ) (7306628412620,7310052288020)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/51394944000:ℚ) (2449765882676,2465920891793), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2579411371388,2595795730573)⟩,⟨powerIntervalFromScaled (370305728609535329/500000000000000000:ℚ) (6432284933677,6436523706285), powerIntervalFromScaled (1535928711221499/2000000000000000:ℚ) (6784386421944,6788317091884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/20557977600:ℚ) (3252067728580,3269182834421), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3424172301094,3441363781092)⟩,⟨powerIntervalFromScaled (328027326083585329/500000000000000000:ℚ) (5382652793152,5387632604712), powerIntervalFromScaled (1375468342040699/2000000000000000:ℚ) (5768889869638,5773629652182)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076), powerIntervalFromScaled (21/64:ℚ) (921136828450,931459021171)⟩ ![
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2187384006973,2202974625845), powerIntervalFromScaled (52007960551/102789888000:ℚ) (2327102870258,2343011323614)⟩,⟨powerIntervalFromScaled (194351977199967389/250000000000000000:ℚ) (6907333665315,6911150256498), powerIntervalFromScaled (16101518405904439/20000000000000000:ℚ) (7271579882808,7275039558764)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2579411371388,2595795730573), powerIntervalFromScaled (27935033291/51394944000:ℚ) (2712624148188,2729212398922)⟩,⟨powerIntervalFromScaled (184696950317267389/250000000000000000:ℚ) (6409023778576,6413281909995), powerIntervalFromScaled (15317463677074439/20000000000000000:ℚ) (6757256651006,6761212048298)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3424172301094,3441363781092), powerIntervalFromScaled (12755637691/20557977600:ℚ) (3601012453669,3618240291381)⟩,⟨powerIntervalFromScaled (162471253005792389/250000000000000000:ℚ) (5308433036600,5313454324060), powerIntervalFromScaled (13627941817662439/20000000000000000:ℚ) (5690945699622,5695737114687)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (921136828450,931459021171), powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163)⟩ ![
    ⟨⟨powerIntervalFromScaled (52007960551/102789888000:ℚ) (2327102870258,2343011323614), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2471439143791,2487634685157)⟩,⟨powerIntervalFromScaled (773886829125867501/1000000000000000000:ℚ) (6861409665502,6865269253126), powerIntervalFromScaled (801402786730239759/1000000000000000000:ℚ) (7222880030815,7226389033038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27935033291/51394944000:ℚ) (2712624148188,2729212398922), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2849415984997,2866181748631)⟩,⟨powerIntervalFromScaled (736032122778467501/1000000000000000000:ℚ) (6373925584828,6378212687772), powerIntervalFromScaled (762850658937239759/1000000000000000000:ℚ) (6718105424507,6722096219493)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12755637691/20557977600:ℚ) (3601012453669,3618240291381), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3782603813548,3799826752002)⟩,⟨powerIntervalFromScaled (642667622441367501/1000000000000000000:ℚ) (5222028051438,5227095672088), powerIntervalFromScaled (674011828389139759/1000000000000000000:ℚ) (5600537805664,5605387112937)⟩⟩]))

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB3T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163), powerIntervalFromScaled (19/64:ℚ) (743545520769,752630519969)⟩ ![
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2471439143791,2487634685157), powerIntervalFromScaled (54974387921/102789888000:ℚ) (2620411043210,2636861510024)⟩,⟨powerIntervalFromScaled (769332127259610653/1000000000000000000:ℚ) (6802149953875,6806064345592), powerIntervalFromScaled (796697200789300639/1000000000000000000:ℚ) (7160644505599,7164215830609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2849415984997,2866181748631), powerIntervalFromScaled (1948955811/3426329600:ℚ) (2989798420571,3006714414075)⟩,⟨powerIntervalFromScaled (732346836854510653/1000000000000000000:ℚ) (6327083637246,6331408956083), powerIntervalFromScaled (758899516668700639/1000000000000000000:ℚ) (6667035424818,6671071881777)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3782603813548,3799826752002), powerIntervalFromScaled (889928211/1370531840:ℚ) (3968961698445,3986137261425)⟩,⟨powerIntervalFromScaled (634404552119510653/1000000000000000000:ℚ) (5123662462494,5128780231184), powerIntervalFromScaled (665580733813600639/1000000000000000000:ℚ) (5497894423542,5502806816445)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (743545520769,752630519969), powerIntervalFromScaled (9/32:ℚ) (662304973886,670759899964)⟩ ![
    ⟨⟨powerIntervalFromScaled (54974387921/102789888000:ℚ) (2620411043210,2636861510024), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2774036354741,2790708197183)⟩,⟨powerIntervalFromScaled (763745789175315839/1000000000000000000:ℚ) (6729692606677,6733672960742), powerIntervalFromScaled (395480713039424833/500000000000000000:ℚ) (7085016940222,7088662912325)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/3426329600:ℚ) (2989798420571,3006714414075), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3133782770261,3150820821365)⟩,⟨powerIntervalFromScaled (727734526757115839/1000000000000000000:ℚ) (6268614492182,6272986786614), powerIntervalFromScaled (377011344171374833/500000000000000000:ℚ) (6604172538765,6608264400107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1370531840:ℚ) (3968961698445,3986137261425), powerIntervalFromScaled (6822782951/10278988800:ℚ) (4160101129505,4177185642016)⟩,⟨powerIntervalFromScaled (625098044692015839/1000000000000000000:ℚ) (5013593808088,5018764347622), powerIntervalFromScaled (328053180277674833/500000000000000000:ℚ) (5383276226626,5388255683298)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (662304973886,670759899964), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2774036354741,2790708197183), powerIntervalFromScaled (3714001811/6424368000:ℚ) (3095316338253,3112324869755)⟩,⟨powerIntervalFromScaled (185204147466364921/250000000000000000:ℚ) (6434903132358,6439139718137), powerIntervalFromScaled (792239154884634721/1000000000000000000:ℚ) (7101841883823,7105471352793)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3133782770261,3150820821365), powerIntervalFromScaled (649651937/1070728000:ℚ) (3432601410712,3449795575523)⟩,⟨powerIntervalFromScaled (176767379822164921/250000000000000000:ℚ) (6008790369097,6013361464777), powerIntervalFromScaled (756264513332634721/1000000000000000000:ℚ) (6633046294403,6637112818097)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/10278988800:ℚ) (4160101129505,4177185642016), powerIntervalFromScaled (296642737/428291200:ℚ) (4556783303987,4573549993148)⟩,⟨powerIntervalFromScaled (148673519381539921/250000000000000000:ℚ) (4659380456710,4664695930000), powerIntervalFromScaled (653632677408234721/1000000000000000000:ℚ) (5353477587645,5358473886382)⟩⟩])

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB3T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB3T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB3T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (3095316338253,3112324869755), powerIntervalFromScaled (16339220929/25697472000:ℚ) (3794456856545,3811678037311)⟩,⟨powerIntervalFromScaled (171916169444373941/250000000000000000:ℚ) (5768033288207,5772773646754), powerIntervalFromScaled (31471829513500621/40000000000000000:ℚ) (7030252413646,7033951689394)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3432601410712,3449795575523), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4073936768393,4091067519294)⟩,⟨powerIntervalFromScaled (164931432394798941/250000000000000000:ℚ) (5426971201114,5431925516912), powerIntervalFromScaled (30122689223664621/40000000000000000:ℚ) (6591878884675,6595981476987)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4556783303987,4573549993148), powerIntervalFromScaled (3856355581/5139494400:ℚ) (5408156912649,5423713207122)⟩,⟨powerIntervalFromScaled (131615290199098941/250000000000000000:ℚ) (3895403146568,3900889881543), powerIntervalFromScaled (25625961650564621/40000000000000000:ℚ) (5197943241304,5203023398323)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556), powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702)⟩ ![
    ⟨⟨powerIntervalFromScaled (16339220929/25697472000:ℚ) (3794456856545,3811678037311), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4569871465867,4586624840602)⟩,⟨powerIntervalFromScaled (159283866439813359/250000000000000000:ℚ) (5156105777037,5161207314521), powerIntervalFromScaled (183768643920027397/250000000000000000:ℚ) (6361744038561,6366041129350)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4073936768393,4091067519294), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4774077957235,4790601242248)⟩,⟨powerIntervalFromScaled (154184456398663359/250000000000000000:ℚ) (4915370504667,4920585093412), powerIntervalFromScaled (176781646123827397/250000000000000000:ℚ) (6009503007616,6014073580627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/5139494400:ℚ) (5408156912649,5423713207122), powerIntervalFromScaled (2076499159/2569747200:ℚ) (6337595346658,6351116696338)⟩,⟨powerIntervalFromScaled (115171570046413359/250000000000000000:ℚ) (3201692272620,3207140791650), powerIntervalFromScaled (143426142517427397/250000000000000000:ℚ) (4419737090181,4425127997157)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4569871465867,4586624840602), powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575)⟩,⟨powerIntervalFromScaled (238787880136168081/500000000000000000:ℚ) (3375653786259,3381131258133), powerIntervalFromScaled (335351426706762769/500000000000000000:ℚ) (5560180774382,5565055223193)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4774077957235,4790601242248), powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575)⟩,⟨powerIntervalFromScaled (238787880136168081/500000000000000000:ℚ) (3375653786259,3381131258133), powerIntervalFromScaled (325141102138362769/500000000000000000:ℚ) (5313201271281,5318219940442)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/2569747200:ℚ) (6337595346658,6351116696338), powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978)⟩,⟨powerIntervalFromScaled (135092137716018081/500000000000000000:ℚ) (1461617759798,1465820067684), powerIntervalFromScaled (246965232667212769/500000000000000000:ℚ) (3546883690817,3552376579447)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB3T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB3T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB3T4Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10868122439033,10872370963371)⟩,⟨powerIntervalFromScaled (404529036629/10000000000000:ℚ) (89729546949,90363202952), powerIntervalFromScaled (137806972607726059/250000000000000000:ℚ) (4167642176696,4173091475015)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575), powerIntervalFromScaled (649651937/642436800:ℚ) (10240736639111,10241880418329)⟩,⟨powerIntervalFromScaled (1035019581671/10000000000000:ℚ) (356847866472,358627970157), powerIntervalFromScaled (137806972607726059/250000000000000000:ℚ) (4167642176696,4173091475015)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978), powerIntervalFromScaled (296642737/256974720:ℚ) (13576607645378,13596110968789)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85789949885651059/250000000000000000:ℚ) (2076919196861,2081798306942)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10868122439033,10872370963371), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16658432783552,16698392947225)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (484102085081234721/1000000000000000000:ℚ) (3443658126729,3449143238183)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10240736639111,10241880418329), powerIntervalFromScaled (649651937/535364000:ℚ) (15100358275720,15129604220925)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (14449839324654687/40000000000000000:ℚ) (2239746227689,2244754893303)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13576607645378,13596110968789), powerIntervalFromScaled (296642737/214145600:ℚ) (20019227799602,20084571338426)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (822719924201334721/1000000000000000000:ℚ) (7506962191088,7510176657466)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB3T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16658432783552,16698392947225), powerIntervalFromScaled (34137785149/25697472000:ℚ) (18311533701279,18363614617448)⟩,⟨powerIntervalFromScaled (12941233454603707/62500000000000000:ℚ) (988584511758,992005738711), powerIntervalFromScaled (452821392680112221/1000000000000000000:ℚ) (3121693688666,3127124200320)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15100358275720,15129604220925), powerIntervalFromScaled (649651937/513949440:ℚ) (16472121053354,16510762436779)⟩,⟨powerIntervalFromScaled (3203267780653707/62500000000000000:ℚ) (127041259477,127872007784), powerIntervalFromScaled (267536174613212221/1000000000000000000:ℚ) (1440615264056,1444788406418)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20019227799602,20084571338426), powerIntervalFromScaled (296642737/205579776:ℚ) (21837835744594,21918060854141)⟩,⟨powerIntervalFromScaled (33946202304916207/62500000000000000:ℚ) (4078085545096,4083550176507), powerIntervalFromScaled (808266016349412221/1000000000000000000:ℚ) (7313960173304,7317376527875)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (34137785149/25697472000:ℚ) (18311533701279,18363614617448), powerIntervalFromScaled (5936833139/4282912000:ℚ) (20047832411690,20113404146038)⟩,⟨powerIntervalFromScaled (72267173746751073/250000000000000000:ℚ) (1614172399621,1618573401096), powerIntervalFromScaled (277228197613107383/500000000000000000:ℚ) (4203560948802,4209003286825)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/513949440:ℚ) (16472121053354,16510762436779), powerIntervalFromScaled (8445475181/6424368000:ℚ) (17907317671177,17956367067409)⟩,⟨powerIntervalFromScaled (26281857548626073/250000000000000000:ℚ) (365113430178,366922222039), powerIntervalFromScaled (169376343681657383/500000000000000000:ℚ) (2037841606141,2042686839626)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (21837835744594,21918060854141), powerIntervalFromScaled (3856355581/2569747200:ℚ) (23740540799985,23837103078054)⟩,⟨powerIntervalFromScaled (160424724829626073/250000000000000000:ℚ) (5210465240031,5215538899966), powerIntervalFromScaled (463413144213907383/500000000000000000:ℚ) (8943440215260,8944931288103)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB3T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561)⟩ ![
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (20047832411690,20113404146038), powerIntervalFromScaled (37104212519/25697472000:ℚ) (21867790307697,21948266706174)⟩,⟨powerIntervalFromScaled (369424310275805591/1000000000000000000:ℚ) (2314652429993,2319714674418), powerIntervalFromScaled (40917818474495399/62500000000000000:ℚ) (5366148835270,5371138002436)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (17907317671177,17956367067409), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19406272457366,19466773033458)⟩,⟨powerIntervalFromScaled (155372836224505591/1000000000000000000:ℚ) (648244718731,650898075908), powerIntervalFromScaled (25408483020020399/62500000000000000:ℚ) (2664262374361,2669528548990)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (23740540799985,23837103078054), powerIntervalFromScaled (2669784633/1713164800:ℚ) (25727772942302,25842169167829)⟩,⟨powerIntervalFromScaled (738695149105305591/1000000000000000000:ℚ) (6407842697580,6412101808584), powerIntervalFromScaled (65254708859839149/62500000000000000:ℚ) (10653321531877,10654329642782)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561), powerIntervalFromScaled (23/32:ℚ) (4932608142184,4948924597562)⟩ ![
    ⟨⟨powerIntervalFromScaled (37104212519/25697472000:ℚ) (21867790307697,21948266706174), powerIntervalFromScaled (25230546241/17131648000:ℚ) (22809281108847,22897753339590)⟩,⟨powerIntervalFromScaled (250501876413615411/500000000000000000:ℚ) (3621773200734,3627268916414), powerIntervalFromScaled (656315046028308923/1000000000000000000:ℚ) (5385792523000,5390770546185)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19406272457366,19466773033458), powerIntervalFromScaled (7146171307/5139494400:ℚ) (20179757574964,20246384247865)⟩,⟨powerIntervalFromScaled (127425983897065411/500000000000000000:ℚ) (1341374231297,1345403252235), powerIntervalFromScaled (391178136855808923/1000000000000000000:ℚ) (2517683503785,2522873080344)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (25727772942302,25842169167829), powerIntervalFromScaled (3263070107/2055797760:ℚ) (26753217139457,26877104174942)⟩,⟨powerIntervalFromScaled (443501008143865411/500000000000000000:ℚ) (8384478699577,8386684610941), powerIntervalFromScaled (1054250129563508923/1000000000000000000:ℚ) (10806000938923,10807253431723)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4932608142184,4948924597562), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (25230546241/17131648000:ℚ) (22809281108847,22897753339590), powerIntervalFromScaled (9646856551/6424368000:ℚ) (23771852351619,23868689684554)⟩,⟨powerIntervalFromScaled (108439459176650311/200000000000000000:ℚ) (4067696952993,4073163174242), powerIntervalFromScaled (87866710108681563/125000000000000000:ℚ) (5957213391384,5961821979310)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/5139494400:ℚ) (20179757574964,20246384247865), powerIntervalFromScaled (4547563559/3212184000:ℚ) (20969299058567,21042323698693)⟩,⟨powerIntervalFromScaled (55848988498990311/200000000000000000:ℚ) (1534208998570,1538508676912), powerIntervalFromScaled (52537135285419063/125000000000000000:ℚ) (2797836160836,2803161625819)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (26753217139457,26877104174942), powerIntervalFromScaled (2076499159/1284873600:ℚ) (27799947987089,27933714939360)⟩,⟨powerIntervalFromScaled (187318179788850311/200000000000000000:ℚ) (9082242519722,9083547878530), powerIntervalFromScaled (138679525793756563/125000000000000000:ℚ) (11646037719567,11648691402341)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB3T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB3T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (49/64:ℚ) (5646696774802,5661797155260)⟩ ![
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (23771852351619,23868689684554), powerIntervalFromScaled (51944306167/34263296000:ℚ) (24261059814497,24362219773420)⟩,⟨powerIntervalFromScaled (30551001588019253/50000000000000000:ℚ) (4848551322249,4853794206168), powerIntervalFromScaled (349623245563653021/500000000000000000:ℚ) (5911351343670,5915992710176)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (20969299058567,21042323698693), powerIntervalFromScaled (73410668881/51394944000:ℚ) (21370102728146,21446429426120)⟩,⟨powerIntervalFromScaled (16538235122759253/50000000000000000:ℚ) (1967620312793,1972401842337), powerIntervalFromScaled (203833728198653021/500000000000000000:ℚ) (2675168454087,2680439838063)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (27799947987089,27933714939360), powerIntervalFromScaled (33520629281/20557977600:ℚ) (28331311536067,28470165873057)⟩,⟨powerIntervalFromScaled (50691479765369253/50000000000000000:ℚ) (10203574307178,10203881767500), powerIntervalFromScaled (555020550545503021/500000000000000000:ℚ) (11655355808617,11658025555514)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5646696774802,5661797155260), powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776)⟩ ![
    ⟨⟨powerIntervalFromScaled (51944306167/34263296000:ℚ) (24261059814497,24362219773420), powerIntervalFromScaled (78658066093/51394944000:ℚ) (24755557287262,24861134098759)⟩,⟨powerIntervalFromScaled (78983293503284407/125000000000000000:ℚ) (5093567269561,5098699820676), powerIntervalFromScaled (360825530639126631/500000000000000000:ℚ) (6191761631360,6196194432657)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73410668881/51394944000:ℚ) (21370102728146,21446429426120), powerIntervalFromScaled (12343386803/8565824000:ℚ) (21774934564559,21854632629318)⟩,⟨powerIntervalFromScaled (42846329923896907/125000000000000000:ℚ) (2073459001327,2078335156383), powerIntervalFromScaled (210500457167076631/500000000000000000:ℚ) (2804723798857,2810052058883)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33520629281/20557977600:ℚ) (28331311536067,28470165873057), powerIntervalFromScaled (5636212003/3426329600:ℚ) (28868015407967,29012056211726)⟩,⟨powerIntervalFromScaled (129861440022909407/125000000000000000:ℚ) (10575801386823,10576686668679), powerIntervalFromScaled (568371636287476631/500000000000000000:ℚ) (12069043608866,12072437657791)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776), powerIntervalFromScaled (51/64:ℚ) (6151415073691,6165398188783)⟩ ![
    ⟨⟨powerIntervalFromScaled (78658066093/51394944000:ℚ) (24755557287262,24861134098759), powerIntervalFromScaled (158799345871/102789888000:ℚ) (25255351288579,25365439806054)⟩,⟨powerIntervalFromScaled (652599940375329873/1000000000000000000:ℚ) (5341052611409,5346055859658), powerIntervalFromScaled (7439477628237551/10000000000000000:ℚ) (6474909900178,6479112873360)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (21774934564559,21854632629318), powerIntervalFromScaled (14941994551/10278988800:ℚ) (22183799184289,22266938365650)⟩,⟨powerIntervalFromScaled (354537668105029873/1000000000000000000:ℚ) (2178894853289,2183857243251), powerIntervalFromScaled (4340976187833551/10000000000000000:ℚ) (2933868502571,2939244559274)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (28868015407967,29012056211726), powerIntervalFromScaled (6822782951/4111595520:ℚ) (29410065723073,29559392669023)⟩,⟨powerIntervalFromScaled (1063845752445829873/1000000000000000000:ℚ) (10950621981991,10952108938484), powerIntervalFromScaled (11633430491206551/10000000000000000:ℚ) (12485685128394,12489830120341)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6151415073691,6165398188783), powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576)⟩ ![
    ⟨⟨powerIntervalFromScaled (158799345871/102789888000:ℚ) (25255351288579,25365439806054), powerIntervalFromScaled (13356879963/8565824000:ℚ) (25760448283862,25875143983083)⟩,⟨powerIntervalFromScaled (21038118951010033/31250000000000000:ℚ) (5590869634452,5595725004421), powerIntervalFromScaled (766135471863239621/1000000000000000000:ℚ) (6760657533547,6764609840007)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/10278988800:ℚ) (22183799184289,22266938365650), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22596701168722,22683351654467)⟩,⟨powerIntervalFromScaled (11439518625103783/31250000000000000:ℚ) (2283785193486,2288825804744), powerIntervalFromScaled (446956239001639621/1000000000000000000:ℚ) (3062458202925,3067873412431)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (29410065723073,29559392669023), powerIntervalFromScaled (8602639373/5139494400:ℚ) (29957468555135,30112181908146)⟩,⟨powerIntervalFromScaled (34021601558803783/31250000000000000:ℚ) (11327913770055,11330025774314), powerIntervalFromScaled (1189839264369539621/1000000000000000000:ℚ) (12905154292825,12910076364636)⟩⟩]))

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB3T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576), powerIntervalFromScaled (53/64:ℚ) (6679211820244,6691820109276)⟩ ![
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (25760448283862,25875143983083), powerIntervalFromScaled (161765773241/102789888000:ℚ) (26270854686199,26390253660916)⟩,⟨powerIntervalFromScaled (173431241620813689/250000000000000000:ℚ) (5842885599144,5847574910553), powerIntervalFromScaled (788213090084788921/1000000000000000000:ℚ) (7048870498394,7052551723848)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22596701168722,22683351654467), powerIntervalFromScaled (25336425543/17131648000:ℚ) (23013645064715,23103877477724)⟩,⟨powerIntervalFromScaled (94337563742313689/250000000000000000:ℚ) (2387993909486,2393105103275), powerIntervalFromScaled (459575471765588921/1000000000000000000:ℚ) (3190354383205,3195800533407)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (29957468555135,30112181908146), powerIntervalFromScaled (11569066743/6852659200:ℚ) (30510229932126,30670430542647)⟩,⟨powerIntervalFromScaled (278356748402638689/250000000000000000:ℚ) (11707557521240,11710317468502), powerIntervalFromScaled (1216230778257888921/1000000000000000000:ℚ) (13327328037273,13333052823492)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6679211820244,6691820109276), powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688)⟩ ![
    ⟨⟨powerIntervalFromScaled (161765773241/102789888000:ℚ) (26270854686199,26390253660916), powerIntervalFromScaled (81624493463/51394944000:ℚ) (26786576857248,26910775814887)⟩,⟨powerIntervalFromScaled (44632153910560183/62500000000000000:ℚ) (6096972373226,6101477840956), powerIntervalFromScaled (202544885932901091/250000000000000000:ℚ) (7339419028663,7342809182816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25336425543/17131648000:ℚ) (23013645064715,23103877477724), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23434635385148,23528520780577)⟩,⟨powerIntervalFromScaled (24274593776285183/62500000000000000:ℚ) (2491390963255,2496565472557), powerIntervalFromScaled (117988510075151091/250000000000000000:ℚ) (3317423981827,3322893287996)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (30510229932126,30670430542647), powerIntervalFromScaled (17501921483/10278988800:ℚ) (31068355836975,31234145137226)⟩,⟨powerIntervalFromScaled (71128249197603933/62500000000000000:ℚ) (12089436934953,12092867244745), powerIntervalFromScaled (310629118991376091/250000000000000000:ℚ) (13752086152778,13758638787610)⟩⟩])

private theorem firstRRRLRLChecked : firstRRRLRL.check smallRowParametersB3T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def firstRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688), powerIntervalFromScaled (109/128:ℚ) (7090279745951,7101681734358)⟩ ![
    ⟨⟨powerIntervalFromScaled (81624493463/51394944000:ℚ) (26786576857248,26910775814887), powerIntervalFromScaled (327981187537/205579776000:ℚ) (27046433330214,27173068735210)⟩,⟨powerIntervalFromScaled (375059069111491349/500000000000000000:ℚ) (6553979785929,6558115244363), powerIntervalFromScaled (805668919593767079/1000000000000000000:ℚ) (7279451898144,7282903555073)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23434635385148,23528520780577), powerIntervalFromScaled (51322503023/34263296000:ℚ) (23646649355649,23742388022294)⟩,⟨powerIntervalFromScaled (207461995506491349/500000000000000000:ℚ) (2745434309348,2750737675549), powerIntervalFromScaled (462600848302167079/1000000000000000000:ℚ) (3221264174540,3226716641779)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (31068355836975,31234145137226), powerIntervalFromScaled (23434776223/13705318400:ℚ) (31349432344873,31518054207846)⟩,⟨powerIntervalFromScaled (589148018097841349/500000000000000000:ℚ) (12721867649124,12726447624443), powerIntervalFromScaled (1240167466857367079/1000000000000000000:ℚ) (13713955427687,13720432934042)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7090279745951,7101681734358), powerIntervalFromScaled (55/64:ℚ) (7230211660126,7241177345678)⟩ ![
    ⟨⟨powerIntervalFromScaled (327981187537/205579776000:ℚ) (27046433330214,27173068735210), powerIntervalFromScaled (54910733537/34263296000:ℚ) (27307621108124,27436717365543)⟩,⟨powerIntervalFromScaled (380186502463318809/500000000000000000:ℚ) (6686066254766,6690085764122), powerIntervalFromScaled (816417979883151681/1000000000000000000:ℚ) (7422615346507,7425918964952)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51322503023/34263296000:ℚ) (23646649355649,23742388022294), powerIntervalFromScaled (4547563559/3023232000:ℚ) (23859676609469,23957286471964)⟩,⟨powerIntervalFromScaled (210197303735068809/500000000000000000:ℚ) (2798790210720,2804116064371), powerIntervalFromScaled (468474890525251681/1000000000000000000:ℚ) (3281549473090,3287012990417)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23434776223/13705318400:ℚ) (31349432344873,31518054207846), powerIntervalFromScaled (2076499159/1209292800:ℚ) (31631852208289,31803332208505)⟩,⟨powerIntervalFromScaled (595336453196268809/500000000000000000:ℚ) (12918423392534,12923370382578), powerIntervalFromScaled (1253079464179351681/1000000000000000000:ℚ) (13923967828200,13930861079140)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7230211660126,7241177345678), powerIntervalFromScaled (111/128:ℚ) (7371601327172,7382113351723)⟩ ![
    ⟨⟨powerIntervalFromScaled (54910733537/34263296000:ℚ) (27307621108124,27436717365543), powerIntervalFromScaled (330947614907/205579776000:ℚ) (27570140972110,27701722562544)⟩,⟨powerIntervalFromScaled (770598570251949013/1000000000000000000:ℚ) (6818610735446,6822509980991), powerIntervalFromScaled (413569258776825553/500000000000000000:ℚ) (7566283079680,7569433998167)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (23859676609469,23957286471964), powerIntervalFromScaled (155266812943/102789888000:ℚ) (24073717701403,24173216737637)⟩,⟨powerIntervalFromScaled (425804120386449013/1000000000000000000:ℚ) (2851871686852,2857218404659), powerIntervalFromScaled (237143967531475553/500000000000000000:ℚ) (3341559169990,3347032044363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (31631852208289,31803332208505), powerIntervalFromScaled (70897614143/41115955200:ℚ) (31915616162736,32089979946391)⟩,⟨powerIntervalFromScaled (1203021680268449013/1000000000000000000:ℚ) (13115486776032,13120806226060), powerIntervalFromScaled (632982127969175553/500000000000000000:ℚ) (14134548208256,14141863093042)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7371601327172,7382113351723), powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105)⟩ ![
    ⟨⟨powerIntervalFromScaled (330947614907/205579776000:ℚ) (27570140972110,27701722562544), powerIntervalFromScaled (20776926787/12848736000:ℚ) (27833993700250,27968085179563)⟩,⟨powerIntervalFromScaled (156158944219929451/200000000000000000:ℚ) (6951598710528,6955373427403), powerIntervalFromScaled (209457601973110183/250000000000000000:ℚ) (7710440297163,7713433906190)⟩⟩,
    ⟨⟨powerIntervalFromScaled (155266812943/102789888000:ℚ) (24073717701403,24173216737637), powerIntervalFromScaled (649651937/428291200:ℚ) (24288773184218,24390179425172)⟩,⟨powerIntervalFromScaled (86230478805789451/200000000000000000:ℚ) (2904664434528,2910030439308), powerIntervalFromScaled (120009958113335183/250000000000000000:ℚ) (3401278497824,3406759086342)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70897614143/41115955200:ℚ) (31915616162736,32089979946391), powerIntervalFromScaled (296642737/171316480:ℚ) (32200724941046,32377998225782)⟩,⟨powerIntervalFromScaled (243068448032449451/200000000000000000:ℚ) (13313044200513,13318741496600), powerIntervalFromScaled (319705428128585183/250000000000000000:ℚ) (14345682571579,14353424918319)⟩⟩]))

private theorem firstRRRLRRChecked : firstRRRLRR.check smallRowParametersB3T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split firstRRRLRL firstRRRLRR

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB3T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split firstRRRLRLChecked firstRRRLRRChecked

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB3T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105), powerIntervalFromScaled (113/128:ℚ) (7658761298139,7668313317195)⟩ ![
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (27833993700250,27968085179563), powerIntervalFromScaled (111304680759/68526592000:ℚ) (28099180067593,28235806066665)⟩,⟨powerIntervalFromScaled (158192269111647409/200000000000000000:ℚ) (7085015880340,7088661853481), powerIntervalFromScaled (848493527494023051/1000000000000000000:ℚ) (7855072409712,7857904151676)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24288773184218,24390179425172), powerIntervalFromScaled (156566116817/102789888000:ℚ) (24504843608676,24608175138252)⟩,⟨powerIntervalFromScaled (87287858791007409/200000000000000000:ℚ) (2957154438275,2962538198598), powerIntervalFromScaled (485730434652723051/1000000000000000000:ℚ) (3460692965607,3466179675136)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (32200724941046,32377998225782), powerIntervalFromScaled (71490899617/41115955200:ℚ) (32487179273387,32667387848067)⟩,⟨powerIntervalFromScaled (245526893927567409/200000000000000000:ℚ) (13511082217458,13517162686649), powerIntervalFromScaled (1291651705634223051/1000000000000000000:ℚ) (14557357071082,14565532646872)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7658761298139,7668313317195), powerIntervalFromScaled (57/64:ℚ) (7804535255767,7813580628348)⟩ ![
    ⟨⟨powerIntervalFromScaled (111304680759/68526592000:ℚ) (28099180067593,28235806066665), powerIntervalFromScaled (167698627981/102789888000:ℚ) (28365700846188,28504886070660)⟩,⟨powerIntervalFromScaled (200274583220281097/250000000000000000:ℚ) (7218848156158,7222361220212), powerIntervalFromScaled (859127754236163109/1000000000000000000:ℚ) (8000165032949,8002830402063)⟩⟩,
    ⟨⟨powerIntervalFromScaled (156566116817/102789888000:ℚ) (24504843608676,24608175138252), powerIntervalFromScaled (78607884377/51394944000:ℚ) (24721929523545,24827204478399)⟩,⟨powerIntervalFromScaled (110416171747356097/250000000000000000:ℚ) (3009327962147,3014727991964), powerIntervalFromScaled (491359595010063109/1000000000000000000:ℚ) (3519788351281,3525279638064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71490899617/41115955200:ℚ) (32487179273387,32667387848067), powerIntervalFromScaled (35893771177/20557977600:ℚ) (32774979887285,32958149611770)⟩,⟨powerIntervalFromScaled (309974563365131097/250000000000000000:ℚ) (13709587525410,13716056435875), powerIntervalFromScaled (1304454108347163109/1000000000000000000:ℚ) (14769558005462,14778172516521)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7804535255767,7813580628348), powerIntervalFromScaled (115/128:ℚ) (7951774274145,7960295038115)⟩ ![
    ⟨⟨powerIntervalFromScaled (167698627981/102789888000:ℚ) (28365700846188,28504886070660), powerIntervalFromScaled (336880469647/205579776000:ℚ) (28633556805104,28775326035131)⟩,⟨powerIntervalFromScaled (162241114693121913/200000000000000000:ℚ) (7353081653741,7356457692970), powerIntervalFromScaled (869732967255511177/1000000000000000000:ℚ) (8145703981241,8148198523446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (24721929523545,24827204478399), powerIntervalFromScaled (52621806897/34263296000:ℚ) (24940031475613,25047268044994)⟩,⟨powerIntervalFromScaled (89365688240261913/200000000000000000:ℚ) (3061171541956,3066586400215), powerIntervalFromScaled (496927168241811177/1000000000000000000:ℚ) (3578550694592,3584045063859)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (32774979887285,32958149611770), powerIntervalFromScaled (24028061697/13705318400:ℚ) (33064127507644,33250284312567)⟩,⟨powerIntervalFromScaled (250426695515061913/200000000000000000:ℚ) (13908546966601,13915409527797), powerIntervalFromScaled (1317228794999111177/1000000000000000000:ℚ) (14982271815890,14991330907711)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7951774274145,7960295038115), powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450)⟩ ![
    ⟨⟨powerIntervalFromScaled (336880469647/205579776000:ℚ) (28633556805104,28775326035131), powerIntervalFromScaled (28196973611/17131648000:ℚ) (28902748710458,29047126800456)⟩,⟨powerIntervalFromScaled (16425659176630879/20000000000000000:ℚ) (7487702687146,7490937635331), powerIntervalFromScaled (176061809384908499/200000000000000000:ℚ) (8291675261884,8293994574759)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52621806897/34263296000:ℚ) (24940031475613,25047268044994), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25159150009709,25268366435290)⟩,⟨powerIntervalFromScaled (9038608517648879/20000000000000000:ℚ) (3112671977928,3118100268178), powerIntervalFromScaled (100486602081588499/200000000000000000:ℚ) (3636966290363,3642462295917)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24028061697/13705318400:ℚ) (33064127507644,33250284312567), powerIntervalFromScaled (18095206957/10278988800:ℚ) (33354622856768,33543792743314)⟩,⟨powerIntervalFromScaled (25286800581710879/20000000000000000:ℚ) (14107947523705,14115208886535), powerIntervalFromScaled (265995128242068499/200000000000000000:ℚ) (15195485082865,15204994340356)⟩⟩]))

private theorem firstRRRRLLChecked : firstRRRRLL.check smallRowParametersB3T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450), powerIntervalFromScaled (117/128:ℚ) (8250654649666,8258071716919)⟩ ![
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (28902748710458,29047126800456), powerIntervalFromScaled (339846897017/205579776000:ℚ) (29173277325436,29320289203838)⟩,⟨powerIntervalFromScaled (831330381600561289/1000000000000000000:ℚ) (7622697762844,7625787603184), powerIntervalFromScaled (890855874828733171/1000000000000000000:ℚ) (8438065069540,8440204802201)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25159150009709,25268366435290), powerIntervalFromScaled (31832944913/20557977600:ℚ) (25379285668715,25490500244431)⟩,⟨powerIntervalFromScaled (456970511525661289/1000000000000000000:ℚ) (3163816327754,3169256697743), powerIntervalFromScaled (507876978888033171/1000000000000000000:ℚ) (3695021682091,3700517925896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (33354622856768,33543792743314), powerIntervalFromScaled (14535494113/8223191040:ℚ) (33646466654377,33838675694066)⟩,⟨powerIntervalFromScaled (1276517796231561289/1000000000000000000:ℚ) (14307776316692,14315441573667), powerIntervalFromScaled (1342694523851533171/1000000000000000000:ℚ) (15409184523143,15419149470775)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8250654649666,8258071716919), powerIntervalFromScaled (59/64:ℚ) (8402299551891,8409137236896)⟩ ![
    ⟨⟨powerIntervalFromScaled (339846897017/205579776000:ℚ) (29173277325436,29320289203838), powerIntervalFromScaled (10039120903/6046464000:ℚ) (29445143410322,29594814079332)⟩,⟨powerIntervalFromScaled (26292116733627343/31250000000000000:ℚ) (7758053574106,7760994339105), powerIntervalFromScaled (450686666872507423/500000000000000000:ℚ) (8584859780929,8586815633931)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31832944913/20557977600:ℚ) (25379285668715,25490500244431), powerIntervalFromScaled (26635729417/17131648000:ℚ) (25600438993577,25713670065467)⟩,⟨powerIntervalFromScaled (7217946403187109/15625000000000000:ℚ) (3214591900010,3220043041265), powerIntervalFromScaled (256629466179257423/500000000000000000:ℚ) (3752703655890,3758198787643)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (33646466654377,33838675694066), powerIntervalFromScaled (12162352217/6852659200:ℚ) (33939659617631,34134933952097)⟩,⟨powerIntervalFromScaled (1258463543330249/976562500000000:ℚ) (14508020599804,14516094785205), powerIntervalFromScaled (677692660510757423/500000000000000000:ℚ) (15623356986794,15633783088748)⟩⟩])

private theorem firstRRRRLRLChecked : firstRRRRLRL.check smallRowParametersB3T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) false)=true :=
  by decide +kernel

private def firstRRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8402299551891,8409137236896), powerIntervalFromScaled (237/256:ℚ) (8478673950690,8485214997218)⟩ ![
    ⟨⟨powerIntervalFromScaled (10039120903/6046464000:ℚ) (29445143410322,29594814079332), powerIntervalFromScaled (684143435089/411159552000:ℚ) (29581578240780,29732587703907)⟩,⟨powerIntervalFromScaled (429977565505461679/500000000000000000:ℚ) (8011489229747,8014141447772), powerIntervalFromScaled (898049852223503821/1000000000000000000:ℚ) (8538385765020,8540400240786)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (25600438993577,25713670065467), powerIntervalFromScaled (18839906173/12092928000:ℚ) (25711397449227,25825643665205)⟩,⟨powerIntervalFromScaled (237742344668211679/500000000000000000:ℚ) (3353956662321,3359431268259), powerIntervalFromScaled (507355448353303821/1000000000000000000:ℚ) (3689447280935,3694943561307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (33939659617631,34134933952097), powerIntervalFromScaled (8602639373/4837171200:ℚ) (34086762259793,34283579066610)⟩,⟨powerIntervalFromScaled (654703375870911679/500000000000000000:ℚ) (14851910441944,14860696532104), powerIntervalFromScaled (1353148988493803821/1000000000000000000:ℚ) (15585547887644,15595892257875)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (237/256:ℚ) (8478673950690,8485214997218), powerIntervalFromScaled (119/128:ℚ) (8555416605454,8561656357757)⟩ ![
    ⟨⟨powerIntervalFromScaled (684143435089/411159552000:ℚ) (29581578240780,29732587703907), powerIntervalFromScaled (114271108129/68526592000:ℚ) (29718347722517,29870702257865)⟩,⟨powerIntervalFromScaled (864978398270100867/1000000000000000000:ℚ) (8080351758094,8082923491571), powerIntervalFromScaled (90324864304113939/100000000000000000:ℚ) (8611118776644,8613041340310)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12092928000:ℚ) (25711397449227,25825643665205), powerIntervalFromScaled (160464028439/102789888000:ℚ) (25822610523328,25937876489370)⟩,⟨powerIntervalFromScaled (477960319114800867/1000000000000000000:ℚ) (3379648863956,3385126840792), powerIntervalFromScaled (50996606619163939/100000000000000000:ℚ) (3717377915081,3722873886281)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/4837171200:ℚ) (34086762259793,34283579066610), powerIntervalFromScaled (73270756039/41115955200:ℚ) (34234202461149,34432568301922)⟩,⟨powerIntervalFromScaled (1315496800171400867/1000000000000000000:ℚ) (14953375302253,14962373732117), powerIntervalFromScaled (135943524744683939/100000000000000000:ℚ) (15691902260873,15702476886132)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8555416605454,8561656357757), powerIntervalFromScaled (239/256:ℚ) (8632527733324,8638461517591)⟩ ![
    ⟨⟨powerIntervalFromScaled (114271108129/68526592000:ℚ) (29718347722517,29870702257865), powerIntervalFromScaled (687109862459/411159552000:ℚ) (29855451949760,30009157844588)⟩,⟨powerIntervalFromScaled (869994105374480521/1000000000000000000:ℚ) (8149298231426,8151788505516), powerIntervalFromScaled (454220004639178937/500000000000000000:ℚ) (8683944299346,8685773916254)⟩⟩,
    ⟨⟨powerIntervalFromScaled (160464028439/102789888000:ℚ) (25822610523328,25937876489370), powerIntervalFromScaled (21438513921/13705318400:ℚ) (25934078282963,26050368611511)⟩,⟨powerIntervalFromScaled (480420385455580521/1000000000000000000:ℚ) (3405241511807,3410722556540), powerIntervalFromScaled (256280542985328937/500000000000000000:ℚ) (3745208275873,3750703627391)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (34234202461149,34432568301922), powerIntervalFromScaled (9789210321/5482127360:ℚ) (34381980310635,34581901755670)⟩,⟨powerIntervalFromScaled (1321579579237680521/1000000000000000000:ℚ) (15054938393696,15064150401897), powerIntervalFromScaled (682857200193278937/500000000000000000:ℚ) (15798366083426,15809172282450)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (239/256:ℚ) (8632527733324,8638461517591), powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072)⟩ ![
    ⟨⟨powerIntervalFromScaled (687109862459/411159552000:ℚ) (29855451949760,30009157844588), powerIntervalFromScaled (43037067259/25697472000:ℚ) (29992891016563,30147954567266)⟩,⟨powerIntervalFromScaled (6835954995146919/7812500000000000:ℚ) (8218327050682,8220734896706), powerIntervalFromScaled (228405984191846461/250000000000000000:ℚ) (8756860697109,8758596338949)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21438513921/13705318400:ℚ) (25934078282963,26050368611511), powerIntervalFromScaled (20139210047/12848736000:ℚ) (26045800795095,26163120105049)⟩,⟨powerIntervalFromScaled (15089527271847051/31250000000000000:ℚ) (3430733103632,3436216918648), powerIntervalFromScaled (128785122636421461/250000000000000000:ℚ) (3772936804312,3778431231363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9789210321/5482127360:ℚ) (34381980310635,34581901755670), powerIntervalFromScaled (9195924847/5139494400:ℚ) (34530095897025,34731579525321)⟩,⟨powerIntervalFromScaled (41489221108322051/31250000000000000:ℚ) (15156598167536,15166024985453), powerIntervalFromScaled (342996608143221461/250000000000000000:ℚ) (15904937763408,15915976847490)⟩⟩]))

private theorem firstRRRRLRRChecked : firstRRRRLRR.check smallRowParametersB3T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) true)=true :=
  by decide +kernel

private def firstRRRRLR : SmallRowFastTree := .split firstRRRRLRL firstRRRRLRR

private theorem firstRRRRLRChecked : firstRRRRLR.check smallRowParametersB3T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  SmallRowFastTree.check_split firstRRRRLRLChecked firstRRRRLRRChecked

private def firstRRRRL : SmallRowFastTree := .split firstRRRRLL firstRRRRLR

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB3T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRLLChecked firstRRRRLRChecked

private def firstRRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072), powerIntervalFromScaled (241/256:ℚ) (8787856273042,8793164027831)⟩ ![
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (29992891016563,30147954567266), powerIntervalFromScaled (230025429943/137053184000:ℚ) (30130665016799,30287092528898)⟩,⟨powerIntervalFromScaled (880002787401825961/1000000000000000000:ℚ) (8287436627233,8289761082669), powerIntervalFromScaled (918800411409535229/1000000000000000000:ℚ) (8829866344230,8831506989030)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (26045800795095,26163120105049), powerIntervalFromScaled (322877012689/205579776000:ℚ) (26157778126571,26276131043279)⟩,⟨powerIntervalFromScaled (485293765255025961/1000000000000000000:ℚ) (3456122151374,3461608444420), powerIntervalFromScaled (517704262847635229/1000000000000000000:ℚ) (3800561955412,3806055158908)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (34530095897025,34731579525321), powerIntervalFromScaled (147431440289/82231910400:ℚ) (34678549308942,34881601708172)⟩,⟨powerIntervalFromScaled (1333723275448025961/1000000000000000000:ℚ) (15258353082753,15267995934522), powerIntervalFromScaled (1378251329336935229/1000000000000000000:ℚ) (16011615716624,16022888989627)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (241/256:ℚ) (8787856273042,8793164027831), powerIntervalFromScaled (121/128:ℚ) (8866074115283,8871061772785)⟩ ![
    ⟨⟨powerIntervalFromScaled (230025429943/137053184000:ℚ) (30130665016799,30287092528898), powerIntervalFromScaled (345779751757/205579776000:ℚ) (30268774044168,30426571832291)⟩,⟨powerIntervalFromScaled (176999147324941667/200000000000000000:ℚ) (8356625382731,8358865491202), powerIntervalFromScaled (461984709587213351/500000000000000000:ℚ) (8902959625176,8904504257297)⟩⟩,
    ⟨⟨powerIntervalFromScaled (322877012689/205579776000:ℚ) (26157778126571,26276131043279), powerIntervalFromScaled (53921110771/34263296000:ℚ) (26270010344118,26389401499368)⟩,⟨powerIntervalFromScaled (97541409520381667/200000000000000000:ℚ) (3481407181008,3486895665160), powerIntervalFromScaled (260126192941063351/500000000000000000:ℚ) (3828082198039,3833573884562)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147431440289/82231910400:ℚ) (34678549308942,34881601708172), powerIntervalFromScaled (24621347171/13705318400:ℚ) (34827340634850,35031968401353)⟩,⟨powerIntervalFromScaled (267956833167801667/200000000000000000:ℚ) (15360201605979,15370061708503), powerIntervalFromScaled (692254538040313351/500000000000000000:ℚ) (16118398366509,16129907124871)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8866074115283,8871061772785), powerIntervalFromScaled (243/256:ℚ) (8944661291426,8949324106141)⟩ ![
    ⟨⟨powerIntervalFromScaled (345779751757/205579776000:ℚ) (30268774044168,30426571832291), powerIntervalFromScaled (693042717199/411159552000:ℚ) (30407218192196,30566392580063)⟩,⟨powerIntervalFromScaled (889981074291385571/1000000000000000000:ℚ) (8425891748983,8428046560249), powerIntervalFromScaled (929130946099951373/1000000000000000000:ℚ) (8976138934461,8977586544589)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53921110771/34263296000:ℚ) (26270010344118,26389401499368), powerIntervalFromScaled (324176316563/205579776000:ℚ) (26382497514350,26502931546355)⟩,⟨powerIntervalFromScaled (490104704286385571/1000000000000000000:ℚ) (3506586732379,3512077126016), powerIntervalFromScaled (522784842729151373/1000000000000000000:ℚ) (3855496014771,3860985896541)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (34827340634850,35031968401353), powerIntervalFromScaled (148024725763/82231910400:ℚ) (34976469963061,35182679701826)⟩,⟨powerIntervalFromScaled (1345837733359585571/1000000000000000000:ℚ) (15462142211409,15472220774369), powerIntervalFromScaled (1390759658276251373/1000000000000000000:ℚ) (16225284144052,16237029676795)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (243/256:ℚ) (8944661291426,8949324106141), powerIntervalFromScaled (61/64:ℚ) (9023618014760,9027951223400)⟩ ![
    ⟨⟨powerIntervalFromScaled (693042717199/411159552000:ℚ) (30407218192196,30566392580063), powerIntervalFromScaled (57877160907/34263296000:ℚ) (30545997554230,30706554874643)⟩,⟨powerIntervalFromScaled (4474793938540027/5000000000000000:ℚ) (8495234167810,8497302737762), powerIntervalFromScaled (467142489145740703/500000000000000000:ℚ) (9049402676510,9050752261646)⟩⟩,
    ⟨⟨powerIntervalFromScaled (324176316563/205579776000:ℚ) (26382497514350,26502931546355), powerIntervalFromScaled (649651937/411159552:ℚ) (26495239703761,26616721257155)⟩,⟨powerIntervalFromScaled (2462433599617027/5000000000000000:ℚ) (3531659359060,3537151385835), powerIntervalFromScaled (262650808271340703/500000000000000000:ℚ) (3882801901749,3888289696600)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148024725763/82231910400:ℚ) (34976469963061,35182679701826), powerIntervalFromScaled (1483213685/822319104:ℚ) (35125937381730,35333735706383)⟩,⟨powerIntervalFromScaled (6759419823972527/5000000000000000:ℚ) (15564173380734,15574471606599), powerIntervalFromScaled (698501530732740703/500000000000000000:ℚ) (16332271487710,16344255076453)⟩⟩]))

private theorem firstRRRRRLLChecked : firstRRRRRLL.check smallRowParametersB3T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9023618014760,9027951223400), powerIntervalFromScaled (245/256:ℚ) (9102944497814,9106943319368)⟩ ![
    ⟨⟨powerIntervalFromScaled (57877160907/34263296000:ℚ) (30545997554230,30706554874643), powerIntervalFromScaled (696009144569/411159552000:ℚ) (30685112223449,30847058818271)⟩,⟨powerIntervalFromScaled (112491108030148751/125000000000000000:ℚ) (8564651090907,8566632481556), powerIntervalFromScaled (23485787548015739/25000000000000000:ℚ) (9122749265521,9123999828978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (26495239703761,26616721257155), powerIntervalFromScaled (108491873479/68526592000:ℚ) (26608236978733,26730770704558)⟩,⟨powerIntervalFromScaled (61856634899286251/125000000000000000:ℚ) (3556623628192,3562117017002), powerIntervalFromScaled (13195067263733239/25000000000000000:ℚ) (3909998368532,3915483799876)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (35125937381730,35333735706383), powerIntervalFromScaled (49539337079/27410636800:ℚ) (35275742978862,35485136511654)⟩,⟨powerIntervalFromScaled (169740355873898751/125000000000000000:ℚ) (15666293603047,15676812687085), powerIntervalFromScaled (35080981781473239/25000000000000000:ℚ) (16439358843339,16451581762307)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (245/256:ℚ) (9102944497814,9106943319368), powerIntervalFromScaled (123/128:ℚ) (9182640952376,9186300588154)⟩ ![
    ⟨⟨powerIntervalFromScaled (696009144569/411159552000:ℚ) (30685112223449,30847058818271), powerIntervalFromScaled (348746179127/205579776000:ℚ) (30824562292855,30987904513001)⟩,⟨powerIntervalFromScaled (452445645659680787/500000000000000000:ℚ) (8634140979729,8636034259202), powerIntervalFromScaled (472285251613056517/500000000000000000:ℚ) (9196177125358,9197327676749)⟩⟩,
    ⟨⟨powerIntervalFromScaled (108491873479/68526592000:ℚ) (26608236978733,26730770704558), powerIntervalFromScaled (163062636187/102789888000:ℚ) (26721489405530,26845079961227)⟩,⟨powerIntervalFromScaled (248601883423880787/500000000000000000:ℚ) (3581478120350,3586972605311), powerIntervalFromScaled (265144024024356517/500000000000000000:ℚ) (3937083937961,3942566734766)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49539337079/27410636800:ℚ) (35275742978862,35485136511654), powerIntervalFromScaled (74457326987/41115955200:ℚ) (35425886842306,35636882214098)⟩,⟨powerIntervalFromScaled (681977183430330787/500000000000000000:ℚ) (15768501374793,15779242505082), powerIntervalFromScaled (704734136667906517/500000000000000000:ℚ) (16546544664122,16559008180153)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9182640952376,9186300588154), powerIntervalFromScaled (247/256:ℚ) (9262707589487,9266023223181)⟩ ![
    ⟨⟨powerIntervalFromScaled (348746179127/205579776000:ℚ) (30824562292855,30987904513001), powerIntervalFromScaled (232991857313/137053184000:ℚ) (30964347855279,31129092060698)⟩,⟨powerIntervalFromScaled (909846056430601811/1000000000000000000:ℚ) (8703702305352,8705506547878), powerIntervalFromScaled (118712746063913857/125000000000000000:ℚ) (9269684689403,9270734244635)⟩⟩,
    ⟨⟨powerIntervalFromScaled (163062636187/102789888000:ℚ) (26721489405530,26845079961227), powerIntervalFromScaled (326774924311/205579776000:ℚ) (26834997050301,26959649099701)⟩,⟨powerIntervalFromScaled (499538767698101811/1000000000000000000:ℚ) (3606221429399,3611716749809), powerIntervalFromScaled (66594709051451357/125000000000000000:ℚ) (3964057146019,3969537042775)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (35425886842306,35636882214098), powerIntervalFromScaled (149211296711/82231910400:ℚ) (35576369059759,35788972910012)⟩,⟨powerIntervalFromScaled (1369978511375701811/1000000000000000000:ℚ) (15870795199673,15881759557109), powerIntervalFromScaled (176961256680338857/125000000000000000:ℚ) (16653827410485,16666532783044)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (247/256:ℚ) (9262707589487,9266023223181), powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189)⟩ ![
    ⟨⟨powerIntervalFromScaled (232991857313/137053184000:ℚ) (30964347855279,31129092060698), powerIntervalFromScaled (87557348203/51394944000:ℚ) (31104469003381,31270621563043)⟩,⟨powerIntervalFromScaled (914793147122913659/1000000000000000000:ℚ) (8773333548351,8775047834257), powerIntervalFromScaled (954825884145440497/1000000000000000000:ℚ) (9343270400458,9344217981725)⟩⟩,
    ⟨⟨powerIntervalFromScaled (326774924311/205579776000:ℚ) (26834997050301,26959649099701), powerIntervalFromScaled (13642690677/8565824000:ℚ) (26948759979082,27074478192396)⟩,⟨powerIntervalFromScaled (501858066625113659/1000000000000000000:ℚ) (3630852162350,3636348062667), powerIntervalFromScaled (535211547080740497/1000000000000000000:ℚ) (3990916541705,3996393278395)⟩⟩,
    ⟨⟨powerIntervalFromScaled (149211296711/82231910400:ℚ) (35576369059759,35788972910012), powerIntervalFromScaled (6229497477/3426329600:ℚ) (35727189718768,35941408695528)⟩,⟨powerIntervalFromScaled (1375995267570913659/1000000000000000000:ℚ) (15973173588578,15984362346891), powerIntervalFromScaled (1421904597393940497/1000000000000000000:ℚ) (16761205550046,16774154031231)⟩⟩]))

private theorem firstRRRRRLRChecked : firstRRRRRLR.check smallRowParametersB3T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRRL : SmallRowFastTree := .split firstRRRRRLL firstRRRRRLR

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB3T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRRLLChecked firstRRRRRLRChecked

private def firstRRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189), powerIntervalFromScaled (249/256:ℚ) (9423952251850,9426565362240)⟩ ![
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (31104469003381,31270621563043), powerIntervalFromScaled (701941999309/411159552000:ℚ) (31244925829649,31412493121530)⟩,⟨powerIntervalFromScaled (5748328443772859/6250000000000000:ℚ) (8843033198684,8844656614384), powerIntervalFromScaled (959942236561904643/1000000000000000000:ℚ) (9416932710610,9417777346383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (26948759979082,27074478192396), powerIntervalFromScaled (65614845637/41115955200:ℚ) (27062778257793,27189567311602)⟩,⟨powerIntervalFromScaled (49234535993531/97656250000000:ℚ) (3655368939238,3660865169045), powerIntervalFromScaled (537649655569104643/1000000000000000000:ℚ) (4017660686897,4023134008970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (35727189718768,35941408695528), powerIntervalFromScaled (29960916437/16446382080:ℚ) (35878348906726,36094189666611)⟩,⟨powerIntervalFromScaled (4318764445444867/3125000000000000:ℚ) (16075635059528,16087049385286), powerIntervalFromScaled (1428111891070004643/1000000000000000000:ℚ) (16868677557520,16881870392073)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (249/256:ℚ) (9423952251850,9426565362240), powerIntervalFromScaled (125/128:ℚ) (9505130695527,9507385249722)⟩ ![
    ⟨⟨powerIntervalFromScaled (701941999309/411159552000:ℚ) (31244925829649,31412493121530), powerIntervalFromScaled (117237535499/68526592000:ℚ) (31385718426402,31554706837468)⟩,⟨powerIntervalFromScaled (462332127869499891/500000000000000000:ℚ) (8912799755568,8914331393555), powerIntervalFromScaled (19301020245158547/20000000000000000:ℚ) (9490670081120,9491410806140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65614845637/41115955200:ℚ) (27062778257793,27189567311602), powerIntervalFromScaled (164361940061/102789888000:ℚ) (27177051952242,27304916529488)⟩,⟨powerIntervalFromScaled (253224749276699891/500000000000000000:ℚ) (3679770392982,3685266706960), powerIntervalFromScaled (10801439629198547/20000000000000000:ℚ) (4044288156234,4049757814571)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29960916437/16446382080:ℚ) (35878348906726,36094189666611), powerIntervalFromScaled (75050612461/41115955200:ℚ) (36029846710879,36247315919065)⟩,⟨powerIntervalFromScaled (694003281723349891/500000000000000000:ℚ) (16178178137588,16189819190213), powerIntervalFromScaled (28686238408352547/20000000000000000:ℚ) (16976241914667,16989680339985)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9505130695527,9507385249722), powerIntervalFromScaled (251/256:ℚ) (9586680158614,9588571270358)⟩ ![
    ⟨⟨powerIntervalFromScaled (117237535499/68526592000:ℚ) (31385718426402,31554706837468), powerIntervalFromScaled (704908426679/411159552000:ℚ) (31526846885789,31697262811984)⟩,⟨powerIntervalFromScaled (464794124526599349/500000000000000000:ℚ) (8982631727361,8984070686199), powerIntervalFromScaled (970152197794515737/1000000000000000000:ℚ) (9564480982314,9565116837585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164361940061/102789888000:ℚ) (27177051952242,27304916529488), powerIntervalFromScaled (109791177353/68526592000:ℚ) (27291581128124,27420525918099)⟩,⟨powerIntervalFromScaled (254360800818599349/500000000000000000:ℚ) (3704055169261,3709551327158), powerIntervalFromScaled (542478508406015737/1000000000000000000:ℚ) (4070797536986,4076263287873)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (36029846710879,36247315919065), powerIntervalFromScaled (50132622553/27410636800:ℚ) (36181683218318,36400787548530)⟩,⟨powerIntervalFromScaled (697000538750449349/500000000000000000:ℚ) (16280801354807,16292670286584), powerIntervalFromScaled (1440504671449115737/1000000000000000000:ℚ) (17083897110219,17097582356361)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9586680158614,9588571270358), powerIntervalFromScaled (63/64:ℚ) (9668600848526,9670123614207)⟩ ![
    ⟨⟨powerIntervalFromScaled (704908426679/411159552000:ℚ) (31526846885789,31697262811984), powerIntervalFromScaled (176597910091/102789888000:ℚ) (31668311299790,31840161146021)⟩,⟨powerIntervalFromScaled (934504518728390817/1000000000000000000:ℚ) (9052527631453,9053873015765), powerIntervalFromScaled (487622889897678917/500000000000000000:ℚ) (9638363893466,9638893926243)⟩⟩,
    ⟨⟨powerIntervalFromScaled (109791177353/68526592000:ℚ) (27291581128124,27420525918099), powerIntervalFromScaled (82505795999/51394944000:ℚ) (27406365851019,27536395549358)⟩,⟨powerIntervalFromScaled (510977942961890817/1000000000000000000:ℚ) (3728221926388,3733717692990), powerIntervalFromScaled (272434610064528917/500000000000000000:ℚ) (4097187428935,4102649034031)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50132622553/27410636800:ℚ) (36181683218318,36400787548530), powerIntervalFromScaled (37673627599/20557977600:ℚ) (36333858515989,36554604650484)⟩,⟨powerIntervalFromScaled (1399988151981290817/1000000000000000000:ℚ) (16383503250145,16395601206231), powerIntervalFromScaled (723345065120828917/500000000000000000:ℚ) (17191641639809,17205574929511)⟩⟩]))

private theorem firstRRRRRRLChecked : firstRRRRRRL.check smallRowParametersB3T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9668600848526,9670123614207), powerIntervalFromScaled (253/256:ℚ) (9750892971969,9752042470671)⟩ ![
    ⟨⟨powerIntervalFromScaled (176597910091/102789888000:ℚ) (31668311299790,31840161146021), powerIntervalFromScaled (13879899099/8061952000:ℚ) (31810111760216,31983401940338)⟩,⟨powerIntervalFromScaled (939413052603902001/1000000000000000000:ℚ) (9122485994148,9123736914611), powerIntervalFromScaled (490165872473185753/500000000000000000:ℚ) (9712317302687,9712740566471)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (27406365851019,27536395549358), powerIntervalFromScaled (330672835933/205579776000:ℚ) (27521406186395,27652525495066)⟩,⟨powerIntervalFromScaled (513218507726802001/1000000000000000000:ℚ) (3752269335188,3757764480286), powerIntervalFromScaled (273622050209585753/500000000000000000:ℚ) (4123456444261,4128913670568)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (36333858515989,36554604650484), powerIntervalFromScaled (150991153133/82231910400:ℚ) (36486372690686,36708767320244)⟩,⟨powerIntervalFromScaled (1405967774223802001/1000000000000000000:ℚ) (16486282369412,16498610487849), powerIntervalFromScaled (726434141468485753/500000000000000000:ℚ) (17299474005913,17313656554592)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (253/256:ℚ) (9750892971969,9752042470671), powerIntervalFromScaled (127/128:ℚ) (9833556734942,9834328028497)⟩ ![
    ⟨⟨powerIntervalFromScaled (13879899099/8061952000:ℚ) (31810111760216,31983401940338), powerIntervalFromScaled (354679033867/205579776000:ℚ) (31952248358711,32126985295514)⟩,⟨powerIntervalFromScaled (944313838576021807/1000000000000000000:ℚ) (9192505350561,9193660923895), powerIntervalFromScaled (985410079995427839/1000000000000000000:ℚ) (9786339706821,9786655261350)⟩⟩,
    ⟨⟨powerIntervalFromScaled (330672835933/205579776000:ℚ) (27521406186395,27652525495066), powerIntervalFromScaled (649651937/403097600:ℚ) (27636702199611,27768915826903)⟩,⟨powerIntervalFromScaled (515443281193921807/1000000000000000000:ℚ) (3776196078881,3781690377243), powerIntervalFromScaled (549603133134327839/1000000000000000000:ℚ) (4149603207421,4155055827254)⟩⟩,
    ⟨⟨powerIntervalFromScaled (150991153133/82231910400:ℚ) (36486372690686,36708767320244), powerIntervalFromScaled (296642737/161239040:ℚ) (36639225829055,36863275652963)⟩,⟨powerIntervalFromScaled (1411939931623021807/1000000000000000000:ℚ) (16589137265198,16601696676924), powerIntervalFromScaled (1459039115740327839/1000000000000000000:ℚ) (17407392717773,17421825733540)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9833556734942,9834328028497), powerIntervalFromScaled (255/256:ℚ) (9916592342750,9916980475789)⟩ ![
    ⟨⟨powerIntervalFromScaled (354679033867/205579776000:ℚ) (31952248358711,32126985295514), powerIntervalFromScaled (710841281419/411159552000:ℚ) (32094721186753,32270911311946)⟩,⟨powerIntervalFromScaled (949206864596850259/1000000000000000000:ℚ) (9262584244498,9263643593458), powerIntervalFromScaled (495240385875962801/500000000000000000:ℚ) (9860429611345,9860636522585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/403097600:ℚ) (27636702199611,27768915826903), powerIntervalFromScaled (331972139807/205579776000:ℚ) (27752253955910,27885566616427)⟩,⟨powerIntervalFromScaled (517652248686850259/1000000000000000000:ℚ) (3800000852965,3805494084303), powerIntervalFromScaled (275973151100012801/500000000000000000:ℚ) (4175626355045,4181074146000)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (36639225829055,36863275652963), powerIntervalFromScaled (151584438607/82231910400:ℚ) (36792418017596,37018129743636)⟩,⟨powerIntervalFromScaled (1417904611631250259/1000000000000000000:ℚ) (16692066496805,16704858325661), powerIntervalFromScaled (732601307460462801/500000000000000000:ℚ) (17515396291350,17530080975022)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (255/256:ℚ) (9916592342750,9916980475789), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (710841281419/411159552000:ℚ) (32094721186753,32270911311946), powerIntervalFromScaled (927505853/535364000:ℚ) (32237530335653,32415180089852)⟩,⟨powerIntervalFromScaled (477046059337537231/500000000000000000:ℚ) (9332721228371,9333683481735), powerIntervalFromScaled (3982175228342501/4000000000000000:ℚ) (9934585530253,9934682870390)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331972139807/205579776000:ℚ) (27752253955910,27885566616427), powerIntervalFromScaled (649651937/401523000:ℚ) (27868061520427,28002477935076)⟩,⟨powerIntervalFromScaled (259922697795387231/500000000000000000:ℚ) (3823682365101,3829174314043), powerIntervalFromScaled (2217094366432101/4000000000000000:ℚ) (4201524535815,4206967280738)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151584438607/82231910400:ℚ) (36792418017596,37018129743636), powerIntervalFromScaled (296642737/160609200:ℚ) (36945949342658,37173329687097)⟩,⟨powerIntervalFromScaled (711930900879687231/500000000000000000:ℚ) (16795068630199,16808093992945), powerIntervalFromScaled (5885435067240501/4000000000000000:ℚ) (17623483249242,17638420794346)⟩⟩]))

private theorem firstRRRRRRRChecked : firstRRRRRRR.check smallRowParametersB3T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split firstRRRRRRL firstRRRRRRR

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB3T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRRLChecked firstRRRRRRRChecked

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB3T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB3T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB3T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB3T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB3T4Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB3T4Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (96806782385,98927592614), powerIntervalFromScaled (1017471559/3212184000:ℚ) (854170933288,864047404634)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (254361917773403021/500000000000000000:ℚ) (3704079070920,3709575228546)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/3212184000:ℚ) (327027211726,332295980716)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (259202256892653021/500000000000000000:ℚ) (3808118484323,3813611300825)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (434129093374,440539807955)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (259202256892653021/500000000000000000:ℚ) (3808118484323,3813611300825)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (854170933288,864047404634), powerIntervalFromScaled (536919011/1284873600:ℚ) (1545409309080,1558953065096)⟩,⟨powerIntervalFromScaled (72150775697790311/200000000000000000:ℚ) (2235264153531,2240269495761), powerIntervalFromScaled (39363833227857899/62500000000000000:ℚ) (5069360987932,5074505236438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/3212184000:ℚ) (327027211726,332295980716), powerIntervalFromScaled (649651937/2141456000:ℚ) (778787883196,788132923445)⟩,⟨powerIntervalFromScaled (87567178530810311/200000000000000000:ℚ) (2971070375188,2976458608418), powerIntervalFromScaled (42658481487620399/62500000000000000:ℚ) (5704925316759,5709707587899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (434129093374,440539807955), powerIntervalFromScaled (296642737/856582400:ℚ) (1033842033748,1044863455735)⟩,⟨powerIntervalFromScaled (82432567885010311/200000000000000000:ℚ) (2718629189964,2723920676222), powerIntervalFromScaled (41989094727320399/62500000000000000:ℚ) (5573862572007,5578728546170)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1545409309080,1558953065096), powerIntervalFromScaled (519/1000:ℚ) (2457299802775,2473469002837)⟩,⟨powerIntervalFromScaled (116487106143851073/250000000000000000:ℚ) (3255576590603,3261035551746), powerIntervalFromScaled (717299000027312221/1000000000000000000:ℚ) (6136967909454,6141442982337)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/2141456000:ℚ) (778787883196,788132923445), powerIntervalFromScaled (649651937/1606092000:ℚ) (1441411830534,1454517594601)⟩,⟨powerIntervalFromScaled (141960891349751073/250000000000000000:ℚ) (4353545885447,4358954253138), powerIntervalFromScaled (793961142615712221/1000000000000000000:ℚ) (7124536922680,7128144036543)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (1033842033748,1044863455735), powerIntervalFromScaled (296642737/642436800:ℚ) (1913476275762,1928319747993)⟩,⟨powerIntervalFromScaled (130115837514951073/250000000000000000:ℚ) (3830363495726,3835855043213), powerIntervalFromScaled (768455727560512221/1000000000000000000:ℚ) (6790766262505,6794691094034)⟩⟩]))

private theorem secondLLChecked : secondLL.check smallRowParametersB3T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (15/32:ℚ) (1976124673794,1991154354867)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2457299802775,2473469002837), powerIntervalFromScaled (2797327981/5139494400:ℚ) (2720578136177,2737177577197)⟩,⟨powerIntervalFromScaled (23853703810113313/40000000000000000:ℚ) (4678372657250,4683681352834), powerIntervalFromScaled (329557208191712207/500000000000000000:ℚ) (5419583180341,5424541783992)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1441411830534,1454517594601), powerIntervalFromScaled (649651937/1511616000:ℚ) (1641088533883,1655006175125)⟩,⟨powerIntervalFromScaled (28182389418401313/40000000000000000:ℚ) (5977474552396,5982068491244), powerIntervalFromScaled (380351606803762207/500000000000000000:ℚ) (6690333439783,6694349137967)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1913476275762,1928319747993), powerIntervalFromScaled (296642737/604646400:ℚ) (2178547386313,2194116525224)⟩,⟨powerIntervalFromScaled (26025948018005313/40000000000000000:ℚ) (5317602217129,5322618464007), powerIntervalFromScaled (356748384542362207/500000000000000000:ℚ) (6089224260183,6093735570961)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1976124673794,1991154354867), powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066)⟩ ![
    ⟨⟨powerIntervalFromScaled (2797327981/5139494400:ℚ) (2720578136177,2737177577197), powerIntervalFromScaled (7318145921/12848736000:ℚ) (2998175219741,3015099188142)⟩,⟨powerIntervalFromScaled (601639595741803277/1000000000000000000:ℚ) (4739564976550,4744851054285), powerIntervalFromScaled (663374916005189741/1000000000000000000:ℚ) (5471140232054,5476068600733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1511616000:ℚ) (1641088533883,1655006175125), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1854618041755,1869277815762)⟩,⟨powerIntervalFromScaled (716221732979803277/1000000000000000000:ℚ) (6123428847960,6127914253596), powerIntervalFromScaled (771323876234589741/1000000000000000000:ℚ) (6828043730817,6831934269990)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2178547386313,2194116525224), powerIntervalFromScaled (889928211/1713164800:ℚ) (2462008114770,2478186128513)⟩,⟨powerIntervalFromScaled (655330901704703277/1000000000000000000:ℚ) (5373929159234,5378913925386), powerIntervalFromScaled (717577990991589741/1000000000000000000:ℚ) (6140475817063,6144948205505)⟩⟩])

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB3T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066), powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626)⟩ ![
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (2998175219741,3015099188142), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3290182383620,3307317997284)⟩,⟨powerIntervalFromScaled (301552496343990123/500000000000000000:ℚ) (4756538430206,4761818024694), powerIntervalFromScaled (663810648747835819/1000000000000000000:ℚ) (5476421894975,5481347125240)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1854618041755,1869277815762), powerIntervalFromScaled (12343386803/25697472000:ℚ) (2082111703907,2097435363263)⟩,⟨powerIntervalFromScaled (362046628045040123/500000000000000000:ℚ) (6222577660512,6226986370020), powerIntervalFromScaled (778166366546435819/1000000000000000000:ℚ) (6917238723703,6921045981445)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2462008114770,2478186128513), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2764006278094,2780664906448)⟩,⟨powerIntervalFromScaled (327885150885790123/500000000000000000:ℚ) (5379224872772,5384206633740), powerIntervalFromScaled (717427359244935819/1000000000000000000:ℚ) (6138581761305,6143055599552)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626), powerIntervalFromScaled (25/64:ℚ) (1337723862777,1350357851364)⟩ ![
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3290182383620,3307317997284), powerIntervalFromScaled (6244307899/10278988800:ℚ) (3441617342543,3458814271996)⟩,⟨powerIntervalFromScaled (308131110242012803/500000000000000000:ℚ) (4909801362750,4915018361834), powerIntervalFromScaled (647817979356500487/1000000000000000000:ℚ) (5283640706919,5288675505036)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/25697472000:ℚ) (2082111703907,2097435363263), powerIntervalFromScaled (8445475181/17131648000:ℚ) (2201128452623,2216752149275)⟩,⟨powerIntervalFromScaled (370234216378062803/500000000000000000:ℚ) (6430459650635,6434699946855), powerIntervalFromScaled (768625047327800487/1000000000000000000:ℚ) (6792965108379,6796887925595)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2764006278094,2780664906448), powerIntervalFromScaled (3856355581/6852659200:ℚ) (2922001182993,2938848565132)⟩,⟨powerIntervalFromScaled (334129395585212803/500000000000000000:ℚ) (5530432357659,5535325059439), powerIntervalFromScaled (700435589909100487/1000000000000000000:ℚ) (5926129233477,5930760095678)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1337723862777,1350357851364), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (6244307899/10278988800:ℚ) (3441617342543,3458814271996), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3596687533756,3613914974790)⟩,⟨powerIntervalFromScaled (153504999495133271/250000000000000000:ℚ) (4883573041490,4888801265337), powerIntervalFromScaled (645293703296727763/1000000000000000000:ℚ) (5253414464466,5258465499565)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/17131648000:ℚ) (2201128452623,2216752149275), powerIntervalFromScaled (649651937/1284873600:ℚ) (2323675666523,2339576803586)⟩,⟨powerIntervalFromScaled (185363453775233271/250000000000000000:ℚ) (6443038490640,6447268271290), powerIntervalFromScaled (769342592288727763/1000000000000000000:ℚ) (6802285922559,6806200189410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/6852659200:ℚ) (2922001182993,2938848565132), powerIntervalFromScaled (296642737/513949440:ℚ) (3084682785497,3101682763445)⟩,⟨powerIntervalFromScaled (166310804778758271/250000000000000000:ℚ) (5493798032821,5498712884427), powerIntervalFromScaled (697255319251727763/1000000000000000000:ℚ) (5886631858996,5891290673139)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB3T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB3T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (23/64:ℚ) (1119109093675,1130620735518)⟩ ![
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3596687533756,3613914974790), powerIntervalFromScaled (10840281123/17131648000:ℚ) (3755403454123,3772629769173)⟩,⟨powerIntervalFromScaled (305414972276028549/500000000000000000:ℚ) (4846334951261,4851578750278), powerIntervalFromScaled (25672817329590557/40000000000000000:ℚ) (5211915436223,5216988340815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2323675666523,2339576803586), powerIntervalFromScaled (26635729417/51394944000:ℚ) (2449765882676,2465920891793)⟩,⟨powerIntervalFromScaled (370750416145028549/500000000000000000:ℚ) (6443638882066,6447868159889), powerIntervalFromScaled (30764864798522557/40000000000000000:ℚ) (6799415086166,6803331988585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3084682785497,3101682763445), powerIntervalFromScaled (12162352217/20557977600:ℚ) (3252067728580,3269182834421)⟩,⟨powerIntervalFromScaled (330587319013628549/500000000000000000:ℚ) (5444494809057,5449438894548), powerIntervalFromScaled (27720836322626557/40000000000000000:ℚ) (5834173757125,5838869083679)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1119109093675,1130620735518), powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076)⟩ ![
    ⟨⟨powerIntervalFromScaled (10840281123/17131648000:ℚ) (3755403454123,3772629769173), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3917775418063,3934968148751)⟩,⟨powerIntervalFromScaled (303347107700635329/500000000000000000:ℚ) (4798193597176,4803456898435), powerIntervalFromScaled (1274801196932099/2000000000000000:ℚ) (5159259042222,5164358985873)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/51394944000:ℚ) (2449765882676,2465920891793), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2579411371388,2595795730573)⟩,⟨powerIntervalFromScaled (370305728609535329/500000000000000000:ℚ) (6432284933677,6436523706285), powerIntervalFromScaled (1535928711221499/2000000000000000:ℚ) (6784386421944,6788317091884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/20557977600:ℚ) (3252067728580,3269182834421), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3424172301094,3441363781092)⟩,⟨powerIntervalFromScaled (328027326083585329/500000000000000000:ℚ) (5382652793152,5387632604712), powerIntervalFromScaled (1375468342040699/2000000000000000:ℚ) (5768889869638,5773629652182)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076), powerIntervalFromScaled (21/64:ℚ) (921136828450,931459021171)⟩ ![
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3917775418063,3934968148751), powerIntervalFromScaled (33820147243/51394944000:ℚ) (4083813564270,4100939443528)⟩,⟨powerIntervalFromScaled (150403774202117389/250000000000000000:ℚ) (4739281374197,4744567559488), powerIntervalFromScaled (12640735583724439/20000000000000000:ℚ) (5095586277606,5100717845292)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2579411371388,2595795730573), powerIntervalFromScaled (27935033291/51394944000:ℚ) (2712624148188,2729212398922)⟩,⟨powerIntervalFromScaled (184696950317267389/250000000000000000:ℚ) (6409023778576,6413281909995), powerIntervalFromScaled (15317463677074439/20000000000000000:ℚ) (6757256651006,6761212048298)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3424172301094,3441363781092), powerIntervalFromScaled (12755637691/20557977600:ℚ) (3601012453669,3618240291381)⟩,⟨powerIntervalFromScaled (162471253005792389/250000000000000000:ℚ) (5308433036600,5313454324060), powerIntervalFromScaled (13627941817662439/20000000000000000:ℚ) (5690945699622,5695737114687)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (921136828450,931459021171), powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163)⟩ ![
    ⟨⟨powerIntervalFromScaled (33820147243/51394944000:ℚ) (4083813564270,4100939443528), powerIntervalFromScaled (574496653/856582400:ℚ) (4253527862063,4270552825844)⟩,⟨powerIntervalFromScaled (595595015057167501/1000000000000000000:ℚ) (4669756896020,4675068680580), powerIntervalFromScaled (625731717329039759/1000000000000000000:ℚ) (5021064038677,5026231109894)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27935033291/51394944000:ℚ) (2712624148188,2729212398922), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2849415984997,2866181748631)⟩,⟨powerIntervalFromScaled (736032122778467501/1000000000000000000:ℚ) (6373925584828,6378212687772), powerIntervalFromScaled (762850658937239759/1000000000000000000:ℚ) (6718105424507,6722096219493)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12755637691/20557977600:ℚ) (3601012453669,3618240291381), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3782603813548,3799826752002)⟩,⟨powerIntervalFromScaled (642667622441367501/1000000000000000000:ℚ) (5222028051438,5227095672088), powerIntervalFromScaled (674011828389139759/1000000000000000000:ℚ) (5600537805664,5605387112937)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB3T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163), powerIntervalFromScaled (19/64:ℚ) (743545520769,752630519969)⟩ ![
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4253527862063,4270552825844), powerIntervalFromScaled (35119451117/51394944000:ℚ) (4426928117393,4443817315996)⟩,⟨powerIntervalFromScaled (588636546662410653/1000000000000000000:ℚ) (4589805431016,4595144742930), powerIntervalFromScaled (618488328962100639/1000000000000000000:ℚ) (4935885549775,4941091178409)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2849415984997,2866181748631), powerIntervalFromScaled (1948955811/3426329600:ℚ) (2989798420571,3006714414075)⟩,⟨powerIntervalFromScaled (732346836854510653/1000000000000000000:ℚ) (6327083637246,6331408956083), powerIntervalFromScaled (758899516668700639/1000000000000000000:ℚ) (6667035424818,6671071881777)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3782603813548,3799826752002), powerIntervalFromScaled (889928211/1370531840:ℚ) (3968961698445,3986137261425)⟩,⟨powerIntervalFromScaled (634404552119510653/1000000000000000000:ℚ) (5123662462494,5128780231184), powerIntervalFromScaled (665580733813600639/1000000000000000000:ℚ) (5497894423542,5502806816445)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (743545520769,752630519969), powerIntervalFromScaled (9/32:ℚ) (662304973886,670759899964)⟩ ![
    ⟨⟨powerIntervalFromScaled (35119451117/51394944000:ℚ) (4426928117393,4443817315996), powerIntervalFromScaled (17884551527/25697472000:ℚ) (4604023978519,4620741787555)⟩,⟨powerIntervalFromScaled (580742430138115839/1000000000000000000:ℚ) (4499639453180,4505007313494), powerIntervalFromScaled (305154859330274833/500000000000000000:ℚ) (4840270898688,4845517193709)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/3426329600:ℚ) (2989798420571,3006714414075), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3133782770261,3150820821365)⟩,⟨powerIntervalFromScaled (727734526757115839/1000000000000000000:ℚ) (6268614492182,6272986786614), powerIntervalFromScaled (377011344171374833/500000000000000000:ℚ) (6604172538765,6608264400107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1370531840:ℚ) (3968961698445,3986137261425), powerIntervalFromScaled (6822782951/10278988800:ℚ) (4160101129505,4177185642016)⟩,⟨powerIntervalFromScaled (625098044692015839/1000000000000000000:ℚ) (5013593808088,5018764347622), powerIntervalFromScaled (328053180277674833/500000000000000000:ℚ) (5383276226626,5388255683298)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (662304973886,670759899964), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (17884551527/25697472000:ℚ) (4604023978519,4620741787555), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4969340354792,4985605465494)⟩,⟨powerIntervalFromScaled (138372132572889921/250000000000000000:ℚ) (4192782620935,4198227095858), powerIntervalFromScaled (609240392506834721/1000000000000000000:ℚ) (4827813837661,4833065224505)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3133782770261,3150820821365), powerIntervalFromScaled (649651937/1070728000:ℚ) (3432601410712,3449795575523)⟩,⟨powerIntervalFromScaled (176767379822164921/250000000000000000:ℚ) (6008790369097,6013361464777), powerIntervalFromScaled (756264513332634721/1000000000000000000:ℚ) (6633046294403,6637112818097)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/10278988800:ℚ) (4160101129505,4177185642016), powerIntervalFromScaled (296642737/428291200:ℚ) (4556783303987,4573549993148)⟩,⟨powerIntervalFromScaled (148673519381539921/250000000000000000:ℚ) (4659380456710,4664695930000), powerIntervalFromScaled (653632677408234721/1000000000000000000:ℚ) (5353477587645,5358473886382)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB3T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB3T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB3T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4969340354792,4985605465494), powerIntervalFromScaled (9916753669/12848736000:ℚ) (5744728601624,5759627875253)⟩,⟨powerIntervalFromScaled (123217423495823941/250000000000000000:ℚ) (3535695791016,3541188055823), powerIntervalFromScaled (23975733447344621/40000000000000000:ℚ) (4713584584618,4718880410119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3432601410712,3449795575523), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4073936768393,4091067519294)⟩,⟨powerIntervalFromScaled (164931432394798941/250000000000000000:ℚ) (5426971201114,5431925516912), powerIntervalFromScaled (30122689223664621/40000000000000000:ℚ) (6591878884675,6595981476987)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4556783303987,4573549993148), powerIntervalFromScaled (3856355581/5139494400:ℚ) (5408156912649,5423713207122)⟩,⟨powerIntervalFromScaled (131615290199098941/250000000000000000:ℚ) (3895403146568,3900889881543), powerIntervalFromScaled (25625961650564621/40000000000000000:ℚ) (5197943241304,5203023398323)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556), powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702)⟩ ![
    ⟨⟨powerIntervalFromScaled (9916753669/12848736000:ℚ) (5744728601624,5759627875253), powerIntervalFromScaled (1761067601/2141456000:ℚ) (6580260784975,6593142113284)⟩,⟨powerIntervalFromScaled (109120934622763359/250000000000000000:ℚ) (2957596969229,2962980873295), powerIntervalFromScaled (135011850293052397/250000000000000000:ℚ) (4044017674775,4049487371647)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4073936768393,4091067519294), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4774077957235,4790601242248)⟩,⟨powerIntervalFromScaled (154184456398663359/250000000000000000:ℚ) (4915370504667,4920585093412), powerIntervalFromScaled (176781646123827397/250000000000000000:ℚ) (6009503007616,6014073580627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/5139494400:ℚ) (5408156912649,5423713207122), powerIntervalFromScaled (2076499159/2569747200:ℚ) (6337595346658,6351116696338)⟩,⟨powerIntervalFromScaled (115171570046413359/250000000000000000:ℚ) (3201692272620,3207140791650), powerIntervalFromScaled (143426142517427397/250000000000000000:ℚ) (4419737090181,4425127997157)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1761067601/2141456000:ℚ) (6580260784975,6593142113284), powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978)⟩,⟨powerIntervalFromScaled (135092137716018081/500000000000000000:ℚ) (1461617759798,1465820067684), powerIntervalFromScaled (234831960751362769/500000000000000000:ℚ) (3293795891654,3299261450621)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4774077957235,4790601242248), powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575)⟩,⟨powerIntervalFromScaled (238787880136168081/500000000000000000:ℚ) (3375653786259,3381131258133), powerIntervalFromScaled (325141102138362769/500000000000000000:ℚ) (5313201271281,5318219940442)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/2569747200:ℚ) (6337595346658,6351116696338), powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978)⟩,⟨powerIntervalFromScaled (135092137716018081/500000000000000000:ℚ) (1461617759798,1465820067684), powerIntervalFromScaled (246965232667212769/500000000000000000:ℚ) (3546883690817,3552376579447)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB3T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB3T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB3T4Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12869507983456,12884759568125)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85789949885651059/250000000000000000:ℚ) (2076919196861,2081798306942)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575), powerIntervalFromScaled (649651937/642436800:ℚ) (10240736639111,10241880418329)⟩,⟨powerIntervalFromScaled (1035019581671/10000000000000:ℚ) (356847866472,358627970157), powerIntervalFromScaled (137806972607726059/250000000000000000:ℚ) (4167642176696,4173091475015)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978), powerIntervalFromScaled (296642737/256974720:ℚ) (13576607645378,13596110968789)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85789949885651059/250000000000000000:ℚ) (2076919196861,2081798306942)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12869507983456,12884759568125), powerIntervalFromScaled (1066432811/803046000:ℚ) (18297900031217,18349878005183)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649250590877034721/1000000000000000000:ℚ) (5300819741628,5305845196395)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10240736639111,10241880418329), powerIntervalFromScaled (649651937/535364000:ℚ) (15100358275720,15129604220925)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (14449839324654687/40000000000000000:ℚ) (2239746227689,2244754893303)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13576607645378,13596110968789), powerIntervalFromScaled (296642737/214145600:ℚ) (20019227799602,20084571338426)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (822719924201334721/1000000000000000000:ℚ) (7506962191088,7510176657466)⟩⟩])

private theorem secondRLChecked : secondRL.check smallRowParametersB3T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18297900031217,18349878005183), powerIntervalFromScaled (1041916289/755808000:ℚ) (19813785681521,19877495989656)⟩,⟨powerIntervalFromScaled (23187903752509957/62500000000000000:ℚ) (2329234148298,2334306397875), powerIntervalFromScaled (604209529900912221/1000000000000000000:ℚ) (4769344910329,4774619553357)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15100358275720,15129604220925), powerIntervalFromScaled (649651937/513949440:ℚ) (16472121053354,16510762436779)⟩,⟨powerIntervalFromScaled (3203267780653707/62500000000000000:ℚ) (127041259477,127872007784), powerIntervalFromScaled (267536174613212221/1000000000000000000:ℚ) (1440615264056,1444788406418)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20019227799602,20084571338426), powerIntervalFromScaled (296642737/205579776:ℚ) (21837835744594,21918060854141)⟩,⟨powerIntervalFromScaled (33946202304916207/62500000000000000:ℚ) (4078085545096,4083550176507), powerIntervalFromScaled (808266016349412221/1000000000000000000:ℚ) (7313960173304,7317376527875)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (19813785681521,19877495989656), powerIntervalFromScaled (122414859/85658240:ℚ) (21393824480619,21470347734385)⟩,⟨powerIntervalFromScaled (109823473252801073/250000000000000000:ℚ) (2985620378615,2991013184468), powerIntervalFromScaled (345075377030457383/500000000000000000:ℚ) (5798702202211,5803421819619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/513949440:ℚ) (16472121053354,16510762436779), powerIntervalFromScaled (8445475181/6424368000:ℚ) (17907317671177,17956367067409)⟩,⟨powerIntervalFromScaled (26281857548626073/250000000000000000:ℚ) (365113430178,366922222039), powerIntervalFromScaled (169376343681657383/500000000000000000:ℚ) (2037841606141,2042686839626)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (21837835744594,21918060854141), powerIntervalFromScaled (3856355581/2569747200:ℚ) (23740540799985,23837103078054)⟩,⟨powerIntervalFromScaled (160424724829626073/250000000000000000:ℚ) (5210465240031,5215538899966), powerIntervalFromScaled (463413144213907383/500000000000000000:ℚ) (8943440215260,8944931288103)⟩⟩])

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB3T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (21/32:ℚ) (4060021534771,4077158959396)⟩ ![
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21393824480619,21470347734385), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22207995791002,22291339742317)⟩,⟨powerIntervalFromScaled (137978827342443119/250000000000000000:ℚ) (4175281810761,4180729667235), powerIntervalFromScaled (43062024950389149/62500000000000000:ℚ) (5784405956535,5789135272567)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (17907317671177,17956367067409), powerIntervalFromScaled (34431552661/25697472000:ℚ) (18648805448889,18703448162013)⟩,⟨powerIntervalFromScaled (50816157106393119/250000000000000000:ℚ) (962073384792,965442043696), powerIntervalFromScaled (20637702573489149/62500000000000000:ℚ) (1962714244981,1967491185360)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (23740540799985,23837103078054), powerIntervalFromScaled (15722065061/10278988800:ℚ) (24723564676742,24828854304395)⟩,⟨powerIntervalFromScaled (196646735326593119/250000000000000000:ℚ) (7027511029629,7031212956951), powerIntervalFromScaled (58921490963376649/62500000000000000:ℚ) (9170055798012,9171242028363)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4060021534771,4077158959396), powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561)⟩ ![
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22207995791002,22291339742317), powerIntervalFromScaled (19011880787/12848736000:ℚ) (23038317600242,23128763100148)⟩,⟨powerIntervalFromScaled (585440648207005591/1000000000000000000:ℚ) (4553233291405,4558584504448), powerIntervalFromScaled (727341741560209101/1000000000000000000:ℚ) (6263643267468,6268019518489)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34431552661/25697472000:ℚ) (18648805448889,18703448162013), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19406272457366,19466773033458)⟩,⟨powerIntervalFromScaled (229521613995705591/1000000000000000000:ℚ) (1150113674842,1153833179740), powerIntervalFromScaled (361142734891209101/1000000000000000000:ℚ) (2238805608193,2243813577465)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15722065061/10278988800:ℚ) (24723564676742,24828854304395), powerIntervalFromScaled (2669784633/1713164800:ℚ) (25727772942302,25842169167829)⟩,⟨powerIntervalFromScaled (836997536781005591/1000000000000000000:ℚ) (7699179627465,7702185670238), powerIntervalFromScaled (998682348328309101/1000000000000000000:ℚ) (9980643315623,9980672186018)⟩⟩])

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB3T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561), powerIntervalFromScaled (23/32:ℚ) (4932608142184,4948924597562)⟩ ![
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (23038317600242,23128763100148), powerIntervalFromScaled (12891137837/8565824000:ℚ) (23884826132389,23982657500170)⟩,⟨powerIntervalFromScaled (309028241040865411/500000000000000000:ℚ) (4930821978869,4936029830906), powerIntervalFromScaled (764805462086308923/1000000000000000000:ℚ) (6743417985995,6747385933965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19406272457366,19466773033458), powerIntervalFromScaled (7146171307/5139494400:ℚ) (20179757574964,20246384247865)⟩,⟨powerIntervalFromScaled (127425983897065411/500000000000000000:ℚ) (1341374231297,1345403252235), powerIntervalFromScaled (391178136855808923/1000000000000000000:ℚ) (2517683503785,2522873080344)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (25727772942302,25842169167829), powerIntervalFromScaled (3263070107/2055797760:ℚ) (26753217139457,26877104174942)⟩,⟨powerIntervalFromScaled (443501008143865411/500000000000000000:ℚ) (8384478699577,8386684610941), powerIntervalFromScaled (1054250129563508923/1000000000000000000:ℚ) (10806000938923,10807253431723)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4932608142184,4948924597562), powerIntervalFromScaled (47/64:ℚ) (5164927998811,5180898604926)⟩ ![
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (23884826132389,23982657500170), powerIntervalFromScaled (77996478959/51394944000:ℚ) (24314161592939,24415793586014)⟩,⟨powerIntervalFromScaled (338273929229999953/500000000000000000:ℚ) (5631530869381,5636360573937), powerIntervalFromScaled (94705508876931563/125000000000000000:ℚ) (6650834403069,6654885223747)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/5139494400:ℚ) (20179757574964,20246384247865), powerIntervalFromScaled (24037121669/17131648000:ℚ) (20572518903655,20642310351035)⟩,⟨powerIntervalFromScaled (153020501358749953/500000000000000000:ℚ) (1755341399259,1759906994206), powerIntervalFromScaled (47536968439694063/125000000000000000:ℚ) (2415435240903,2420563878784)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (26753217139457,26877104174942), powerIntervalFromScaled (10975781269/6852659200:ℚ) (27273918593447,27402696645687)⟩,⟨powerIntervalFromScaled (481693479583399953/500000000000000000:ℚ) (9466631842607,9467406536486), powerIntervalFromScaled (132041797122844063/125000000000000000:ℚ) (10837361727556,10838664818544)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5164927998811,5180898604926), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (77996478959/51394944000:ℚ) (24314161592939,24415793586014), powerIntervalFromScaled (4915383181/3212184000:ℚ) (24747557076940,24853062055631)⟩,⟨powerIntervalFromScaled (138537068858490311/200000000000000000:ℚ) (5830023036958,5834721222577), powerIntervalFromScaled (775172440065182341/1000000000000000000:ℚ) (6878166017062,6882009969477)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24037121669/17131648000:ℚ) (20572518903655,20642310351035), powerIntervalFromScaled (4547563559/3212184000:ℚ) (20969299058567,21042323698693)⟩,⟨powerIntervalFromScaled (63704215072810311/200000000000000000:ℚ) (1861528587376,1866206722779), powerIntervalFromScaled (394098604371382341/1000000000000000000:ℚ) (2545353119467,2550558109562)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/6852659200:ℚ) (27273918593447,27402696645687), powerIntervalFromScaled (2076499159/1284873600:ℚ) (27799947987089,27933714939360)⟩,⟨powerIntervalFromScaled (197732208868650311/200000000000000000:ℚ) (9833820310806,9834066336985), powerIntervalFromScaled (1083237728438082341/1000000000000000000:ℚ) (11244750978458,11246723570211)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB3T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB3T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB3T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (49/64:ℚ) (5646696774802,5661797155260)⟩ ![
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (24747557076940,24853062055631), powerIntervalFromScaled (26431927611/17131648000:ℚ) (25185016964789,25294467710647)⟩,⟨powerIntervalFromScaled (35429525214624253/50000000000000000:ℚ) (6027793876486,6032350991362), powerIntervalFromScaled (396235642425003021/500000000000000000:ℚ) (7104899905117,7108526368168)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (20969299058567,21042323698693), powerIntervalFromScaled (73410668881/51394944000:ℚ) (21370102728146,21446429426120)⟩,⟨powerIntervalFromScaled (16538235122759253/50000000000000000:ℚ) (1967620312793,1972401842337), powerIntervalFromScaled (203833728198653021/500000000000000000:ℚ) (2675168454087,2680439838063)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (27799947987089,27933714939360), powerIntervalFromScaled (33520629281/20557977600:ℚ) (28331311536067,28470165873057)⟩,⟨powerIntervalFromScaled (50691479765369253/50000000000000000:ℚ) (10203574307178,10203881767500), powerIntervalFromScaled (555020550545503021/500000000000000000:ℚ) (11655355808617,11658025555514)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5646696774802,5661797155260), powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776)⟩ ![
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (25185016964789,25294467710647), powerIntervalFromScaled (7994543477/5139494400:ℚ) (25626545605519,25740015318700)⟩,⟨powerIntervalFromScaled (90532757881934407/125000000000000000:ℚ) (6224709500896,6229116535311), powerIntervalFromScaled (404769591636176631/500000000000000000:ℚ) (7330896096052,7334295036081)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73410668881/51394944000:ℚ) (21370102728146,21446429426120), powerIntervalFromScaled (12343386803/8565824000:ℚ) (21774934564559,21854632629318)⟩,⟨powerIntervalFromScaled (42846329923896907/125000000000000000:ℚ) (2073459001327,2078335156383), powerIntervalFromScaled (210500457167076631/500000000000000000:ℚ) (2804723798857,2810052058883)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33520629281/20557977600:ℚ) (28331311536067,28470165873057), powerIntervalFromScaled (5636212003/3426329600:ℚ) (28868015407967,29012056211726)⟩,⟨powerIntervalFromScaled (129861440022909407/125000000000000000:ℚ) (10575801386823,10576686668679), powerIntervalFromScaled (568371636287476631/500000000000000000:ℚ) (12069043608866,12072437657791)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776), powerIntervalFromScaled (51/64:ℚ) (6151415073691,6165398188783)⟩ ![
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (25626545605519,25740015318700), powerIntervalFromScaled (80595086707/51394944000:ℚ) (26072147317271,26189709613951)⟩,⟨powerIntervalFromScaled (739698772201029873/1000000000000000000:ℚ) (6420640058848,6424888538474), powerIntervalFromScaled (8263747436134551/10000000000000000:ℚ) (7556018533616,7559180497843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (21774934564559,21854632629318), powerIntervalFromScaled (14941994551/10278988800:ℚ) (22183799184289,22266938365650)⟩,⟨powerIntervalFromScaled (354537668105029873/1000000000000000000:ℚ) (2178894853289,2183857243251), powerIntervalFromScaled (4340976187833551/10000000000000000:ℚ) (2933868502571,2939244559274)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (28868015407967,29012056211726), powerIntervalFromScaled (6822782951/4111595520:ℚ) (29410065723073,29559392669023)⟩,⟨powerIntervalFromScaled (1063845752445829873/1000000000000000000:ℚ) (10950621981991,10952108938484), powerIntervalFromScaled (11633430491206551/10000000000000000:ℚ) (12485685128394,12489830120341)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6151415073691,6165398188783), powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576)⟩ ![
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (26072147317271,26189709613951), powerIntervalFromScaled (6770394887/4282912000:ℚ) (26521826387764,26643555297590)⟩,⟨powerIntervalFromScaled (23590606540672533/31250000000000000:ℚ) (6615459541128,6619541520134), powerIntervalFromScaled (842976603313939621/1000000000000000000:ℚ) (7780134896872,7783051006641)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/10278988800:ℚ) (22183799184289,22266938365650), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22596701168722,22683351654467)⟩,⟨powerIntervalFromScaled (11439518625103783/31250000000000000:ℚ) (2283785193486,2288825804744), powerIntervalFromScaled (446956239001639621/1000000000000000000:ℚ) (3062458202925,3067873412431)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (29410065723073,29559392669023), powerIntervalFromScaled (8602639373/5139494400:ℚ) (29957468555135,30112181908146)⟩,⟨powerIntervalFromScaled (34021601558803783/31250000000000000:ℚ) (11327913770055,11330025774314), powerIntervalFromScaled (1189839264369539621/1000000000000000000:ℚ) (12905154292825,12910076364636)⟩⟩]))

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB3T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576), powerIntervalFromScaled (105/128:ℚ) (6545092142344,6558068847941)⟩ ![
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (26521826387764,26643555297590), powerIntervalFromScaled (6525565169/4111595520:ℚ) (26748196264245,26872036370284)⟩,⟨powerIntervalFromScaled (784945772862941371/1000000000000000000:ℚ) (7005975286708,7009697988716), powerIntervalFromScaled (836391361021588921/1000000000000000000:ℚ) (7690987254362,7694002327512)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22596701168722,22683351654467), powerIntervalFromScaled (151368901321/102789888000:ℚ) (22804667594928,22893100189363)⟩,⟨powerIntervalFromScaled (392433250958741371/1000000000000000000:ℚ) (2529563089566,2534759339081), powerIntervalFromScaled (438497742929488921/1000000000000000000:ℚ) (2977672444884,2983062766101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (29957468555135,30112181908146), powerIntervalFromScaled (69117757721/41115955200:ℚ) (30233179050534,30390623389545)⟩,⟨powerIntervalFromScaled (1128509989600041371/1000000000000000000:ℚ) (11940998536489,11944166094587), powerIntervalFromScaled (1188250062947688921/1000000000000000000:ℚ) (12879870970428,12884745618916)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6545092142344,6558068847941), powerIntervalFromScaled (53/64:ℚ) (6679211820244,6691820109276)⟩ ![
    ⟨⟨powerIntervalFromScaled (6525565169/4111595520:ℚ) (26748196264245,26872036370284), powerIntervalFromScaled (4817317093/3023232000:ℚ) (26975587074753,27101557038331)⟩,⟨powerIntervalFromScaled (198124941130388689/250000000000000000:ℚ) (7105275118054,7108901212149), powerIntervalFromScaled (105547776004138683/125000000000000000:ℚ) (7799205720649,7802100461380)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151368901321/102789888000:ℚ) (22804667594928,22893100189363), powerIntervalFromScaled (25336425543/17131648000:ℚ) (23013645064715,23103877477724)⟩,⟨powerIntervalFromScaled (99536724397463689/250000000000000000:ℚ) (2583867588726,2589093286631), powerIntervalFromScaled (55576781496551183/125000000000000000:ℚ) (3038906659563,3044315311506)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69117757721/41115955200:ℚ) (30233179050534,30390623389545), powerIntervalFromScaled (11569066743/6852659200:ℚ) (30510229932126,30670430542647)⟩,⟨powerIntervalFromScaled (285249510787613689/250000000000000000:ℚ) (12135384586519,12138896783388), powerIntervalFromScaled (150158694808088683/125000000000000000:ℚ) (13087468379336,13092734601101)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6679211820244,6691820109276), powerIntervalFromScaled (107/128:ℚ) (6814781710908,6827004845896)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (26975587074753,27101557038331), powerIntervalFromScaled (54812811033/34263296000:ℚ) (27203999346899,27332117880326)⟩,⟨powerIntervalFromScaled (99999274751056747/125000000000000000:ℚ) (7204232161641,7207759922113), powerIntervalFromScaled (213078437568876091/250000000000000000:ℚ) (7907097576208,7909870118446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25336425543/17131648000:ℚ) (23013645064715,23103877477724), powerIntervalFromScaled (30533641039/20557977600:ℚ) (23223634141134,23315684136551)⟩,⟨powerIntervalFromScaled (50474999625581747/125000000000000000:ℚ) (2637957935253,2643211270523), powerIntervalFromScaled (112667593974501091/250000000000000000:ℚ) (3099927272401,3105352357970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (30510229932126,30670430542647), powerIntervalFromScaled (13942208639/8223191040:ℚ) (30788621946375,30951604186520)⟩,⟨powerIntervalFromScaled (144182310468219247/125000000000000000:ℚ) (12330334253827,12334196772992), powerIntervalFromScaled (303565595223726091/250000000000000000:ℚ) (13295691317722,13301355247996)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6814781710908,6827004845896), powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688)⟩ ![
    ⟨⟨powerIntervalFromScaled (54812811033/34263296000:ℚ) (27203999346899,27332117880326), powerIntervalFromScaled (41272021259/25697472000:ℚ) (27433433606475,27563719472891)⟩,⟨powerIntervalFromScaled (50464308039935183/62500000000000000:ℚ) (7302831885283,7306259650802), powerIntervalFromScaled (215046457132928937/250000000000000000:ℚ) (8014647668571,8017296214359)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30533641039/20557977600:ℚ) (23223634141134,23315684136551), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23434635385148,23528520780577)⟩,⟨powerIntervalFromScaled (25587025503903933/62500000000000000:ℚ) (2691818582407,2697097791410), powerIntervalFromScaled (114166489825078937/250000000000000000:ℚ) (3160718326126,3166157999730)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13942208639/8223191040:ℚ) (30788621946375,30951604186520), powerIntervalFromScaled (17501921483/10278988800:ℚ) (31068355836975,31234145137226)⟩,⟨powerIntervalFromScaled (72868199286660183/62500000000000000:ℚ) (12525833299115,12530051764311), powerIntervalFromScaled (306807098741303937/250000000000000000:ℚ) (13504525155722,13510592868046)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB3T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688), powerIntervalFromScaled (109/128:ℚ) (7090279745951,7101681734358)⟩ ![
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (27433433606475,27563719472891), powerIntervalFromScaled (165737736973/102789888000:ℚ) (27663890377471,27796362390693)⟩,⟨powerIntervalFromScaled (407401906572841349/500000000000000000:ℚ) (7401059958625,7404386131778), powerIntervalFromScaled (867998285142067079/1000000000000000000:ℚ) (8121841045433,8124363864478)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23434635385148,23528520780577), powerIntervalFromScaled (51322503023/34263296000:ℚ) (23646649355649,23742388022294)⟩,⟨powerIntervalFromScaled (207461995506491349/500000000000000000:ℚ) (2745434309348,2750737675549), powerIntervalFromScaled (462600848302167079/1000000000000000000:ℚ) (3221264174540,3226716641779)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (31068355836975,31234145137226), powerIntervalFromScaled (23434776223/13705318400:ℚ) (31349432344873,31518054207846)⟩,⟨powerIntervalFromScaled (589148018097841349/500000000000000000:ℚ) (12721867649124,12726447624443), powerIntervalFromScaled (1240167466857367079/1000000000000000000:ℚ) (13713955427687,13720432934042)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7090279745951,7101681734358), powerIntervalFromScaled (55/64:ℚ) (7230211660126,7241177345678)⟩ ![
    ⟨⟨powerIntervalFromScaled (165737736973/102789888000:ℚ) (27663890377471,27796362390693), powerIntervalFromScaled (5546246297/3426329600:ℚ) (27895370182085,28030047206458)⟩,⟨powerIntervalFromScaled (411059354826168809/500000000000000000:ℚ) (7498902249135,7502125295956), powerIntervalFromScaled (875750963974651681/1000000000000000000:ℚ) (8228662950762,8231058379979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51322503023/34263296000:ℚ) (23646649355649,23742388022294), powerIntervalFromScaled (4547563559/3023232000:ℚ) (23859676609469,23957286471964)⟩,⟨powerIntervalFromScaled (210197303735068809/500000000000000000:ℚ) (2798790210720,2804116064371), powerIntervalFromScaled (468474890525251681/1000000000000000000:ℚ) (3281549473090,3287012990417)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23434776223/13705318400:ℚ) (31349432344873,31518054207846), powerIntervalFromScaled (2076499159/1209292800:ℚ) (31631852208289,31803332208505)⟩,⟨powerIntervalFromScaled (595336453196268809/500000000000000000:ℚ) (12918423392534,12923370382578), powerIntervalFromScaled (1253079464179351681/1000000000000000000:ℚ) (13923967828200,13930861079140)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7230211660126,7241177345678), powerIntervalFromScaled (111/128:ℚ) (7371601327172,7382113351723)⟩ ![
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (27895370182085,28030047206458), powerIntervalFromScaled (167037040847/102789888000:ℚ) (28127873540737,28264774490985)⟩,⟨powerIntervalFromScaled (829373477648049013/1000000000000000000:ℚ) (7596344818264,7599463267765), powerIntervalFromScaled (441721855198875553/500000000000000000:ℚ) (8335098821082,8337365264128)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (23859676609469,23957286471964), powerIntervalFromScaled (155266812943/102789888000:ℚ) (24073717701403,24173216737637)⟩,⟨powerIntervalFromScaled (425804120386449013/1000000000000000000:ℚ) (2851871686852,2857218404659), powerIntervalFromScaled (237143967531475553/500000000000000000:ℚ) (3341559169990,3347032044363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (31631852208289,31803332208505), powerIntervalFromScaled (70897614143/41115955200:ℚ) (31915616162736,32089979946391)⟩,⟨powerIntervalFromScaled (1203021680268449013/1000000000000000000:ℚ) (13115486776032,13120806226060), powerIntervalFromScaled (632982127969175553/500000000000000000:ℚ) (14134548208256,14141863093042)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7371601327172,7382113351723), powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105)⟩ ![
    ⟨⟨powerIntervalFromScaled (167037040847/102789888000:ℚ) (28127873540737,28264774490985), powerIntervalFromScaled (10480418299/6424368000:ℚ) (28361400972082,28500544813158)⟩,⟨powerIntervalFromScaled (167313595592469451/200000000000000000:ℚ) (7693373917753,7696386361449), powerIntervalFromScaled (222769092812985183/250000000000000000:ℚ) (8441134281882,8443270208698)⟩⟩,
    ⟨⟨powerIntervalFromScaled (155266812943/102789888000:ℚ) (24073717701403,24173216737637), powerIntervalFromScaled (649651937/428291200:ℚ) (24288773184218,24390179425172)⟩,⟨powerIntervalFromScaled (86230478805789451/200000000000000000:ℚ) (2904664434528,2910030439308), powerIntervalFromScaled (120009958113335183/250000000000000000:ℚ) (3401278497824,3406759086342)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70897614143/41115955200:ℚ) (31915616162736,32089979946391), powerIntervalFromScaled (296642737/171316480:ℚ) (32200724941046,32377998225782)⟩,⟨powerIntervalFromScaled (243068448032449451/200000000000000000:ℚ) (13313044200513,13318741496600), powerIntervalFromScaled (319705428128585183/250000000000000000:ℚ) (14345682571579,14353424918319)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB3T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB3T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB3T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105), powerIntervalFromScaled (113/128:ℚ) (7658761298139,7668313317195)⟩ ![
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (28361400972082,28500544813158), powerIntervalFromScaled (56112114907/34263296000:ℚ) (28595952993024,28737358739963)⟩,⟨powerIntervalFromScaled (168740414548287409/200000000000000000:ℚ) (7789975986097,7792881077526), powerIntervalFromScaled (898648794823823051/1000000000000000000:ℚ) (8546755144184,8548759090521)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24288773184218,24390179425172), powerIntervalFromScaled (156566116817/102789888000:ℚ) (24504843608676,24608175138252)⟩,⟨powerIntervalFromScaled (87287858791007409/200000000000000000:ℚ) (2957154438275,2962538198598), powerIntervalFromScaled (485730434652723051/1000000000000000000:ℚ) (3460692965607,3466179675136)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (32200724941046,32377998225782), powerIntervalFromScaled (71490899617/41115955200:ℚ) (32487179273387,32667387848067)⟩,⟨powerIntervalFromScaled (245526893927567409/200000000000000000:ℚ) (13511082217458,13517162686649), powerIntervalFromScaled (1291651705634223051/1000000000000000000:ℚ) (14557357071082,14565532646872)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7658761298139,7668313317195), powerIntervalFromScaled (57/64:ℚ) (7804535255767,7813580628348)⟩ ![
    ⟨⟨powerIntervalFromScaled (56112114907/34263296000:ℚ) (28595952993024,28737358739963), powerIntervalFromScaled (84492998329/51394944000:ℚ) (28831530118727,28975216836499)⟩,⟨powerIntervalFromScaled (212693906356056097/250000000000000000:ℚ) (7886137645129,7888934099377), powerIntervalFromScaled (906160830820063109/1000000000000000000:ℚ) (8651947401228,8653817968183)⟩⟩,
    ⟨⟨powerIntervalFromScaled (156566116817/102789888000:ℚ) (24504843608676,24608175138252), powerIntervalFromScaled (78607884377/51394944000:ℚ) (24721929523545,24827204478399)⟩,⟨powerIntervalFromScaled (110416171747356097/250000000000000000:ℚ) (3009327962147,3014727991964), powerIntervalFromScaled (491359595010063109/1000000000000000000:ℚ) (3519788351281,3525279638064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71490899617/41115955200:ℚ) (32487179273387,32667387848067), powerIntervalFromScaled (35893771177/20557977600:ℚ) (32774979887285,32958149611770)⟩,⟨powerIntervalFromScaled (309974563365131097/250000000000000000:ℚ) (13709587525410,13716056435875), powerIntervalFromScaled (1304454108347163109/1000000000000000000:ℚ) (14769558005462,14778172516521)⟩⟩])

private theorem secondRRRRLLLChecked : secondRRRRLLL.check smallRowParametersB3T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7804535255767,7813580628348), powerIntervalFromScaled (229/256:ℚ) (7877971520018,7886756842865)⟩ ![
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (28831530118727,28975216836499), powerIntervalFromScaled (6639640103/4030976000:ℚ) (28949703256381,29094537624497)⟩,⟨powerIntervalFromScaled (173216265891931363/200000000000000000:ℚ) (8095496717075,8098050631900), powerIntervalFromScaled (901654126192111177/1000000000000000000:ℚ) (8588789942560,8590740820787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (24721929523545,24827204478399), powerIntervalFromScaled (63016237889/41115955200:ℚ) (24830853460831,24937106946013)⟩,⟨powerIntervalFromScaled (91024253988291363/200000000000000000:ℚ) (3145020198329,3150456273434), powerIntervalFromScaled (485911058343711177/1000000000000000000:ℚ) (3462584198910,3468071078126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (32774979887285,32958149611770), powerIntervalFromScaled (28774345489/16446382080:ℚ) (32919385276453,33104045295412)⟩,⟨powerIntervalFromScaled (252085261263091363/200000000000000000:ℚ) (14043916345130,14051049182317), powerIntervalFromScaled (1302604893283611177/1000000000000000000:ℚ) (14738846713651,14747397414473)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (229/256:ℚ) (7877971520018,7886756842865), powerIntervalFromScaled (115/128:ℚ) (7951774274145,7960295038115)⟩ ![
    ⟨⟨powerIntervalFromScaled (6639640103/4030976000:ℚ) (28949703256381,29094537624497), powerIntervalFromScaled (33927129719/20557977600:ℚ) (29068132862629,29214119665992)⟩,⟨powerIntervalFromScaled (173921162896981913/200000000000000000:ℚ) (8143954060623,8146450679976), powerIntervalFromScaled (452665498129145079/500000000000000000:ℚ) (8640306906123,8642192327000)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63016237889/41115955200:ℚ) (24830853460831,24937106946013), powerIntervalFromScaled (52621806897/34263296000:ℚ) (24940031475613,25047268044994)⟩,⟨powerIntervalFromScaled (91544166985981913/200000000000000000:ℚ) (3171452990754,3176895058014), powerIntervalFromScaled (244322917079245079/500000000000000000:ℚ) (3491259160794,3496748424340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28774345489/16446382080:ℚ) (32919385276453,33104045295412), powerIntervalFromScaled (24028061697/13705318400:ℚ) (33064127507644,33250284312567)⟩,⟨powerIntervalFromScaled (253314803298421913/200000000000000000:ℚ) (14144538646864,14151873652312), powerIntervalFromScaled (654473730457895079/500000000000000000:ℚ) (14844267231885,14853037368760)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7951774274145,7960295038115), powerIntervalFromScaled (231/256:ℚ) (8025943741786,8034195419200)⟩ ![
    ⟨⟨powerIntervalFromScaled (33927129719/20557977600:ℚ) (29068132862629,29214119665992), powerIntervalFromScaled (339920949127/205579776000:ℚ) (29186819001384,29333963031098)⟩,⟨powerIntervalFromScaled (1091393878793919/1250000000000000:ℚ) (8192294168235,8194733202347), powerIntervalFromScaled (181798533997748499/200000000000000000:ℚ) (8691708667342,8693528320782)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52621806897/34263296000:ℚ) (24940031475613,25047268044994), powerIntervalFromScaled (316380493319/205579776000:ℚ) (25049463635932,25157687849933)⟩,⟨powerIntervalFromScaled (575381205416919/1250000000000000:ℚ) (3197798778706,3203246491038), powerIntervalFromScaled (98273030374448499/200000000000000000:ℚ) (3519846845456,3525338136032)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24028061697/13705318400:ℚ) (33064127507644,33250284312567), powerIntervalFromScaled (144465012919/82231910400:ℚ) (33209206671068,33396866762253)⟩,⟨powerIntervalFromScaled (795446604710397/625000000000000:ℚ) (14245271857919,14252810328664), powerIntervalFromScaled (263056608620848499/200000000000000000:ℚ) (14949810222044,14958801173590)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (231/256:ℚ) (8025943741786,8034195419200), powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450)⟩ ![
    ⟨⟨powerIntervalFromScaled (339920949127/205579776000:ℚ) (29186819001384,29333963031098), powerIntervalFromScaled (14190441711/8565824000:ℚ) (29305761736452,29454067789811)⟩,⟨powerIntervalFromScaled (17532183569190879/20000000000000000:ℚ) (8240515427209,8242896593885), powerIntervalFromScaled (456319564581817283/500000000000000000:ℚ) (8742993548369,8744747132212)⟩⟩,
    ⟨⟨powerIntervalFromScaled (316380493319/205579776000:ℚ) (25049463635932,25157687849933), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25159150009709,25268366435290)⟩,⟨powerIntervalFromScaled (9257472838286879/20000000000000000:ℚ) (3224055940166,3229508956087), powerIntervalFromScaled (247034496855767283/500000000000000000:ℚ) (3548345575796,3553838542044)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144465012919/82231910400:ℚ) (33209206671068,33396866762253), powerIntervalFromScaled (18095206957/10278988800:ℚ) (33354622856768,33543792743314)⟩,⟨powerIntervalFromScaled (25576958908558879/20000000000000000:ℚ) (14346114364681,14353857590423), powerIntervalFromScaled (660805812256967283/500000000000000000:ℚ) (15055474027550,15064687164870)⟩⟩]))

private theorem secondRRRRLLRChecked : secondRRRRLLR.check smallRowParametersB3T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRRLL : SmallRowFastTree := .split secondRRRRLLL secondRRRRLLR

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB3T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLLChecked secondRRRRLLRChecked

private def secondRRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450), powerIntervalFromScaled (233/256:ℚ) (8175383707983,8183083555423)⟩ ![
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (29305761736452,29454067789811), powerIntervalFromScaled (341220253001/205579776000:ℚ) (29424961131531,29574434012015)⟩,⟨powerIntervalFromScaled (880088024183703713/1000000000000000000:ℚ) (8288616235549,8290939260139), powerIntervalFromScaled (916270355646433171/1000000000000000000:ℚ) (8794159882075,8795847102055)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25159150009709,25268366435290), powerIntervalFromScaled (105893265731/68526592000:ℚ) (25269090664744,25379303875390)⟩,⟨powerIntervalFromScaled (465426851509403713/1000000000000000000:ℚ) (3250222868742,3255680852350), powerIntervalFromScaled (496757341983933171/1000000000000000000:ℚ) (3576753690101,3582247986579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (33354622856768,33543792743314), powerIntervalFromScaled (48352766131/27410636800:ℚ) (33500376154629,33691062354420)⟩,⟨powerIntervalFromScaled (1284974136215303713/1000000000000000000:ℚ) (14447064561958,14455013825069), powerIntervalFromScaled (1327933189886933171/1000000000000000000:ℚ) (15161257000226,15170693686912)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (233/256:ℚ) (8175383707983,8183083555423), powerIntervalFromScaled (117/128:ℚ) (8250654649666,8258071716919)⟩ ![
    ⟨⟨powerIntervalFromScaled (341220253001/205579776000:ℚ) (29424961131531,29574434012015), powerIntervalFromScaled (170934952469/102789888000:ℚ) (29544417250217,29695061767477)⟩,⟨powerIntervalFromScaled (883551623707861289/1000000000000000000:ℚ) (8336595001859,8338859617228), powerIntervalFromScaled (919886331382165073/1000000000000000000:ℚ) (8845206011943,8846826581661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (105893265731/68526592000:ℚ) (25269090664744,25379303875390), powerIntervalFromScaled (31832944913/20557977600:ℚ) (25379285668715,25490500244431)⟩,⟨powerIntervalFromScaled (467964577029161289/1000000000000000000:ℚ) (3276297973468,3281760594409), powerIntervalFromScaled (499430179077565073/1000000000000000000:ℚ) (3605069541862,3610564829017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48352766131/27410636800:ℚ) (33500376154629,33691062354420), powerIntervalFromScaled (14535494113/8223191040:ℚ) (33646466654377,33838675694066)⟩,⟨powerIntervalFromScaled (1291093126017661289/1000000000000000000:ℚ) (14548120852882,14556277428420), powerIntervalFromScaled (1334247724041065073/1000000000000000000:ℚ) (15267157500191,15276819092335)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8250654649666,8258071716919), powerIntervalFromScaled (235/256:ℚ) (8326293191126,8333422876979)⟩ ![
    ⟨⟨powerIntervalFromScaled (170934952469/102789888000:ℚ) (29544417250217,29695061767477), powerIntervalFromScaled (913385485/548212736:ℚ) (29664130155997,29815951125852)⟩,⟨powerIntervalFromScaled (886999960607655149/1000000000000000000:ℚ) (8384450145279,8386656091772), powerIntervalFromScaled (461743519198507423/500000000000000000:ℚ) (8896130291989,8897683932881)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31832944913/20557977600:ℚ) (25379285668715,25490500244431), powerIntervalFromScaled (318979101067/205579776000:ℚ) (25489735089180,25601955616478)⟩,⟨powerIntervalFromScaled (470486802457455149/1000000000000000000:ℚ) (3302279678614,3307746612061), powerIntervalFromScaled (251043743729807423/500000000000000000:ℚ) (3633291499581,3638787443725)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (33646466654377,33838675694066), powerIntervalFromScaled (145651583867/82231910400:ℚ) (33792894445575,33986632860575)⟩,⟨powerIntervalFromScaled (1297204901023655149/1000000000000000000:ℚ) (14649281648831,14657646804548), powerIntervalFromScaled (670277605934657423/500000000000000000:ℚ) (15373173895771,15383061741979)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (235/256:ℚ) (8326293191126,8333422876979), powerIntervalFromScaled (59/64:ℚ) (8402299551891,8409137236896)⟩ ![
    ⟨⟨powerIntervalFromScaled (913385485/548212736:ℚ) (29664130155997,29815951125852), powerIntervalFromScaled (85792302203/51394944000:ℚ) (29784099912254,29937102156679)⟩,⟨powerIntervalFromScaled (6956507957282617/7812500000000000:ℚ) (8432180095377,8434327120792), powerIntervalFromScaled (463536229398906053/500000000000000000:ℚ) (8946931086681,8948417527989)⟩⟩,
    ⟨⟨powerIntervalFromScaled (318979101067/205579776000:ℚ) (25489735089180,25601955616478), powerIntervalFromScaled (26635729417/17131648000:ℚ) (25600438993577,25713670065467)⟩,⟨powerIntervalFromScaled (14781047245327343/31250000000000000:ℚ) (3328166423502,3333637350124), powerIntervalFromScaled (252364624838306053/500000000000000000:ℚ) (3661417946602,3666914219882)⟩⟩,
    ⟨⟨powerIntervalFromScaled (145651583867/82231910400:ℚ) (33792894445575,33986632860575), powerIntervalFromScaled (12162352217/6852659200:ℚ) (33939659617631,34134933952097)⟩,⟨powerIntervalFromScaled (20364210117030859/15625000000000000:ℚ) (14750545369323,14759120365675), powerIntervalFromScaled (673427819169806053/500000000000000000:ℚ) (15479304563424,15489420004818)⟩⟩]))

private theorem secondRRRRLRLChecked : secondRRRRLRL.check smallRowParametersB3T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8402299551891,8409137236896), powerIntervalFromScaled (237/256:ℚ) (8478673950690,8485214997218)⟩ ![
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (29784099912254,29937102156679), powerIntervalFromScaled (343818860749/205579776000:ℚ) (29904326582270,30058514929387)⟩,⟨powerIntervalFromScaled (446925390602061679/500000000000000000:ℚ) (8479783292077,8481871151635), powerIntervalFromScaled (930642574771503821/1000000000000000000:ℚ) (8997606770856,8999025749598)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (25600438993577,25713670065467), powerIntervalFromScaled (18839906173/12092928000:ℚ) (25711397449227,25825643665205)⟩,⟨powerIntervalFromScaled (237742344668211679/500000000000000000:ℚ) (3353956662321,3359431268259), powerIntervalFromScaled (507355448353303821/1000000000000000000:ℚ) (3689447280935,3694943561307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (33939659617631,34134933952097), powerIntervalFromScaled (8602639373/4837171200:ℚ) (34086762259793,34283579066610)⟩,⟨powerIntervalFromScaled (654703375870911679/500000000000000000:ℚ) (14851910441944,14860696532104), powerIntervalFromScaled (1353148988493803821/1000000000000000000:ℚ) (15585547887644,15595892257875)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (237/256:ℚ) (8478673950690,8485214997218), powerIntervalFromScaled (119/128:ℚ) (8555416605454,8561656357757)⟩ ![
    ⟨⟨powerIntervalFromScaled (343818860749/205579776000:ℚ) (29904326582270,30058514929387), powerIntervalFromScaled (57411418781/34263296000:ℚ) (30024810229218,30180189513287)⟩,⟨powerIntervalFromScaled (897253232419100867/1000000000000000000:ℚ) (8527258185578,8529286641889), powerIntervalFromScaled (93419736858333939/100000000000000000:ℚ) (9048155729624,9049506990561)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12092928000:ℚ) (25711397449227,25825643665205), powerIntervalFromScaled (160464028439/102789888000:ℚ) (25822610523328,25937876489370)⟩,⟨powerIntervalFromScaled (477960319114800867/1000000000000000000:ℚ) (3379648863956,3385126840792), powerIntervalFromScaled (50996606619163939/100000000000000000:ℚ) (3717377915081,3722873886281)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/4837171200:ℚ) (34086762259793,34283579066610), powerIntervalFromScaled (73270756039/41115955200:ℚ) (34234202461149,34432568301922)⟩,⟨powerIntervalFromScaled (1315496800171400867/1000000000000000000:ℚ) (14953375302253,14962373732117), powerIntervalFromScaled (135943524744683939/100000000000000000:ℚ) (15691902260873,15702476886132)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8555416605454,8561656357757), powerIntervalFromScaled (239/256:ℚ) (8632527733324,8638461517591)⟩ ![
    ⟨⟨powerIntervalFromScaled (57411418781/34263296000:ℚ) (30024810229218,30180189513287), powerIntervalFromScaled (345118164623/205579776000:ℚ) (30145550916169,30302125977583)⟩,⟨powerIntervalFromScaled (900640356044580521/1000000000000000000:ℚ) (8574603236264,8576572059299), powerIntervalFromScaled (468868411288928937/500000000000000000:ℚ) (9098576358312,9099859653920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (160464028439/102789888000:ℚ) (25822610523328,25937876489370), powerIntervalFromScaled (21438513921/13705318400:ℚ) (25934078282963,26050368611511)⟩,⟨powerIntervalFromScaled (480420385455580521/1000000000000000000:ℚ) (3405241511807,3410722556540), powerIntervalFromScaled (256280542985328937/500000000000000000:ℚ) (3745208275873,3750703627391)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (34234202461149,34432568301922), powerIntervalFromScaled (9789210321/5482127360:ℚ) (34381980310635,34581901755670)⟩,⟨powerIntervalFromScaled (1321579579237680521/1000000000000000000:ℚ) (15054938393696,15064150401897), powerIntervalFromScaled (682857200193278937/500000000000000000:ℚ) (15798366083426,15809172282450)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (239/256:ℚ) (8632527733324,8638461517591), powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072)⟩ ![
    ⟨⟨powerIntervalFromScaled (345118164623/205579776000:ℚ) (30145550916169,30302125977583), powerIntervalFromScaled (4322097707/2569747200:ℚ) (30266548706093,30424324391363)⟩,⟨powerIntervalFromScaled (28250379250615801/31250000000000000:ℚ) (8621816914632,8623725881688), powerIntervalFromScaled (235315229794271461/250000000000000000:ℚ) (9148867062368,9150082152807)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21438513921/13705318400:ℚ) (25934078282963,26050368611511), powerIntervalFromScaled (20139210047/12848736000:ℚ) (26045800795095,26163120105049)⟩,⟨powerIntervalFromScaled (15089527271847051/31250000000000000:ℚ) (3430733103632,3436216918648), powerIntervalFromScaled (128785122636421461/250000000000000000:ℚ) (3772936804312,3778431231363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9789210321/5482127360:ℚ) (34381980310635,34581901755670), powerIntervalFromScaled (9195924847/5139494400:ℚ) (34530095897025,34731579525321)⟩,⟨powerIntervalFromScaled (41489221108322051/31250000000000000:ℚ) (15156598167536,15166024985453), powerIntervalFromScaled (342996608143221461/250000000000000000:ℚ) (15904937763408,15915976847490)⟩⟩]))

private theorem secondRRRRLRRChecked : secondRRRRLRR.check smallRowParametersB3T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split secondRRRRLRL secondRRRRLRR

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB3T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRRLRLChecked secondRRRRLRRChecked

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB3T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072), powerIntervalFromScaled (241/256:ℚ) (8787856273042,8793164027831)⟩ ![
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (30266548706093,30424324391363), powerIntervalFromScaled (115472489499/68526592000:ℚ) (30387803661853,30546784823605)⟩,⟨powerIntervalFromScaled (907368556354825961/1000000000000000000:ℚ) (8668897701213,8670746596889), powerIntervalFromScaled (944769640880235229/1000000000000000000:ℚ) (9199026257292,9200172910375)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (26045800795095,26163120105049), powerIntervalFromScaled (322877012689/205579776000:ℚ) (26157778126571,26276131043279)⟩,⟨powerIntervalFromScaled (485293765255025961/1000000000000000000:ℚ) (3456122151374,3461608444420), powerIntervalFromScaled (517704262847635229/1000000000000000000:ℚ) (3800561955412,3806055158908)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (34530095897025,34731579525321), powerIntervalFromScaled (147431440289/82231910400:ℚ) (34678549308942,34881601708172)⟩,⟨powerIntervalFromScaled (1333723275448025961/1000000000000000000:ℚ) (15258353082753,15267995934522), powerIntervalFromScaled (1378251329336935229/1000000000000000000:ℚ) (16011615716624,16022888989627)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (241/256:ℚ) (8787856273042,8793164027831), powerIntervalFromScaled (121/128:ℚ) (8866074115283,8871061772785)⟩ ![
    ⟨⟨powerIntervalFromScaled (115472489499/68526592000:ℚ) (30387803661853,30546784823605), powerIntervalFromScaled (173533560217/102789888000:ℚ) (30509315846212,30669507343175)⟩,⟨powerIntervalFromScaled (182141920226021667/200000000000000000:ℚ) (8715844086490,8717632702648), powerIntervalFromScaled (474131485131413351/500000000000000000:ℚ) (9249052368552,9250130359714)⟩⟩,
    ⟨⟨powerIntervalFromScaled (322877012689/205579776000:ℚ) (26157778126571,26276131043279), powerIntervalFromScaled (53921110771/34263296000:ℚ) (26270010344118,26389401499368)⟩,⟨powerIntervalFromScaled (97541409520381667/200000000000000000:ℚ) (3481407181008,3486895665160), powerIntervalFromScaled (260126192941063351/500000000000000000:ℚ) (3828082198039,3833573884562)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147431440289/82231910400:ℚ) (34678549308942,34881601708172), powerIntervalFromScaled (24621347171/13705318400:ℚ) (34827340634850,35031968401353)⟩,⟨powerIntervalFromScaled (267956833167801667/200000000000000000:ℚ) (15360201605979,15370061708503), powerIntervalFromScaled (692254538040313351/500000000000000000:ℚ) (16118398366509,16129907124871)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8866074115283,8871061772785), powerIntervalFromScaled (243/256:ℚ) (8944661291426,8949324106141)⟩ ![
    ⟨⟨powerIntervalFromScaled (173533560217/102789888000:ℚ) (30509315846212,30669507343175), powerIntervalFromScaled (347716772371/205579776000:ℚ) (30631085321830,30792492018828)⟩,⟨powerIntervalFromScaled (914035254495785571/1000000000000000000:ℚ) (8762654570829,8764382706568), powerIntervalFromScaled (951740889976451373/1000000000000000000:ℚ) (9298943831520,9299952943789)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53921110771/34263296000:ℚ) (26270010344118,26389401499368), powerIntervalFromScaled (324176316563/205579776000:ℚ) (26382497514350,26502931546355)⟩,⟨powerIntervalFromScaled (490104704286385571/1000000000000000000:ℚ) (3506586732379,3512077126016), powerIntervalFromScaled (522784842729151373/1000000000000000000:ℚ) (3855496014771,3860985896541)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (34827340634850,35031968401353), powerIntervalFromScaled (148024725763/82231910400:ℚ) (34976469963061,35182679701826)⟩,⟨powerIntervalFromScaled (1345837733359585571/1000000000000000000:ℚ) (15462142211409,15472220774369), powerIntervalFromScaled (1390759658276251373/1000000000000000000:ℚ) (16225284144052,16237029676795)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (243/256:ℚ) (8944661291426,8949324106141), powerIntervalFromScaled (61/64:ℚ) (9023618014760,9027951223400)⟩ ![
    ⟨⟨powerIntervalFromScaled (347716772371/205579776000:ℚ) (30631085321830,30792492018828), powerIntervalFromScaled (29030535359/17131648000:ℚ) (30753112151265,30915738919208)⟩,⟨powerIntervalFromScaled (4586727503357027/5000000000000000:ℚ) (8809327664404,8810995126026), powerIntervalFromScaled (477601691373990703/500000000000000000:ℚ) (9348699091396,9349639115359)⟩⟩,
    ⟨⟨powerIntervalFromScaled (324176316563/205579776000:ℚ) (26382497514350,26502931546355), powerIntervalFromScaled (649651937/411159552:ℚ) (26495239703761,26616721257155)⟩,⟨powerIntervalFromScaled (2462433599617027/5000000000000000:ℚ) (3531659359060,3537151385835), powerIntervalFromScaled (262650808271340703/500000000000000000:ℚ) (3882801901749,3888289696600)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148024725763/82231910400:ℚ) (34976469963061,35182679701826), powerIntervalFromScaled (1483213685/822319104:ℚ) (35125937381730,35333735706383)⟩,⟨powerIntervalFromScaled (6759419823972527/5000000000000000:ℚ) (15564173380734,15574471606599), powerIntervalFromScaled (698501530732740703/500000000000000000:ℚ) (16332271487710,16344255076453)⟩⟩]))

private theorem secondRRRRRLLChecked : secondRRRRRLL.check smallRowParametersB3T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9023618014760,9027951223400), powerIntervalFromScaled (245/256:ℚ) (9102944497814,9106943319368)⟩ ![
    ⟨⟨powerIntervalFromScaled (29030535359/17131648000:ℚ) (30753112151265,30915738919208), powerIntervalFromScaled (69803215249/41115955200:ℚ) (30875396396973,31039248112850)⟩,⟨powerIntervalFromScaled (115080040493086251/125000000000000000:ℚ) (8855861887117,8857468488099), powerIntervalFromScaled (23966260784463239/25000000000000000:ℚ) (9398316603126,9399187336903)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (26495239703761,26616721257155), powerIntervalFromScaled (108491873479/68526592000:ℚ) (26608236978733,26730770704558)⟩,⟨powerIntervalFromScaled (61856634899286251/125000000000000000:ℚ) (3556623628192,3562117017002), powerIntervalFromScaled (13195067263733239/25000000000000000:ℚ) (3909998368532,3915483799876)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (35125937381730,35333735706383), powerIntervalFromScaled (49539337079/27410636800:ℚ) (35275742978862,35485136511654)⟩,⟨powerIntervalFromScaled (169740355873898751/125000000000000000:ℚ) (15666293603047,15676812687085), powerIntervalFromScaled (35080981781473239/25000000000000000:ℚ) (16439358843339,16451581762307)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (245/256:ℚ) (9102944497814,9106943319368), powerIntervalFromScaled (123/128:ℚ) (9182640952376,9186300588154)⟩ ![
    ⟨⟨powerIntervalFromScaled (69803215249/41115955200:ℚ) (30875396396973,31039248112850), powerIntervalFromScaled (10284286123/6046464000:ℚ) (30997938121309,31163019668179)⟩,⟨powerIntervalFromScaled (461959854335880787/500000000000000000:ℚ) (8902255768539,8903801329499), powerIntervalFromScaled (481041009371956517/500000000000000000:ℚ) (9447794831356,9448596080563)⟩⟩,
    ⟨⟨powerIntervalFromScaled (108491873479/68526592000:ℚ) (26608236978733,26730770704558), powerIntervalFromScaled (163062636187/102789888000:ℚ) (26721489405530,26845079961227)⟩,⟨powerIntervalFromScaled (248601883423880787/500000000000000000:ℚ) (3581478120350,3586972605311), powerIntervalFromScaled (265144024024356517/500000000000000000:ℚ) (3937083937961,3942566734766)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49539337079/27410636800:ℚ) (35275742978862,35485136511654), powerIntervalFromScaled (74457326987/41115955200:ℚ) (35425886842306,35636882214098)⟩,⟨powerIntervalFromScaled (681977183430330787/500000000000000000:ℚ) (15768501374793,15779242505082), powerIntervalFromScaled (704734136667906517/500000000000000000:ℚ) (16546544664122,16559008180153)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9182640952376,9186300588154), powerIntervalFromScaled (247/256:ℚ) (9262707589487,9266023223181)⟩ ![
    ⟨⟨powerIntervalFromScaled (10284286123/6046464000:ℚ) (30997938121309,31163019668179), powerIntervalFromScaled (116771793373/68526592000:ℚ) (31120737386528,31287053653510)⟩,⟨powerIntervalFromScaled (927183639276001811/1000000000000000000:ℚ) (8948507847829,8949992196495), powerIntervalFromScaled (120687265974063857/125000000000000000:ℚ) (9497132250330,9497863828055)⟩⟩,
    ⟨⟨powerIntervalFromScaled (163062636187/102789888000:ℚ) (26721489405530,26845079961227), powerIntervalFromScaled (326774924311/205579776000:ℚ) (26834997050301,26959649099701)⟩,⟨powerIntervalFromScaled (499538767698101811/1000000000000000000:ℚ) (3606221429399,3611716749809), powerIntervalFromScaled (66594709051451357/125000000000000000:ℚ) (3964057146019,3969537042775)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (35425886842306,35636882214098), powerIntervalFromScaled (149211296711/82231910400:ℚ) (35576369059759,35788972910012)⟩,⟨powerIntervalFromScaled (1369978511375701811/1000000000000000000:ℚ) (15870795199673,15881759557109), powerIntervalFromScaled (176961256680338857/125000000000000000:ℚ) (16653827410485,16666532783044)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (247/256:ℚ) (9262707589487,9266023223181), powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189)⟩ ![
    ⟨⟨powerIntervalFromScaled (116771793373/68526592000:ℚ) (31120737386528,31287053653510), powerIntervalFromScaled (43870629007/25697472000:ℚ) (31243794254783,31411350137048)⟩,⟨powerIntervalFromScaled (930432100247813659/1000000000000000000:ℚ) (8994616673672,8996039644851), powerIntervalFromScaled (968898741545940497/1000000000000000000:ℚ) (9546327343849,9546989070615)⟩⟩,
    ⟨⟨powerIntervalFromScaled (326774924311/205579776000:ℚ) (26834997050301,26959649099701), powerIntervalFromScaled (13642690677/8565824000:ℚ) (26948759979082,27074478192396)⟩,⟨powerIntervalFromScaled (501858066625113659/1000000000000000000:ℚ) (3630852162350,3636348062667), powerIntervalFromScaled (535211547080740497/1000000000000000000:ℚ) (3990916541705,3996393278395)⟩⟩,
    ⟨⟨powerIntervalFromScaled (149211296711/82231910400:ℚ) (35576369059759,35788972910012), powerIntervalFromScaled (6229497477/3426329600:ℚ) (35727189718768,35941408695528)⟩,⟨powerIntervalFromScaled (1375995267570913659/1000000000000000000:ℚ) (15973173588578,15984362346891), powerIntervalFromScaled (1421904597393940497/1000000000000000000:ℚ) (16761205550046,16774154031231)⟩⟩]))

private theorem secondRRRRRLRChecked : secondRRRRRLR.check smallRowParametersB3T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRRL : SmallRowFastTree := .split secondRRRRRLL secondRRRRRLR

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB3T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRRLLChecked secondRRRRRLRChecked

private def secondRRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189), powerIntervalFromScaled (249/256:ℚ) (9423952251850,9426565362240)⟩ ![
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (31243794254783,31411350137048), powerIntervalFromScaled (351614683993/205579776000:ℚ) (31367108788127,31535909186891)⟩,⟨powerIntervalFromScaled (5835406725899109/6250000000000000:ℚ) (9040580804208,9041942239754), powerIntervalFromScaled (972283843098004643/1000000000000000000:ℚ) (9595378605194,9595970308930)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (26948759979082,27074478192396), powerIntervalFromScaled (65614845637/41115955200:ℚ) (27062778257793,27189567311602)⟩,⟨powerIntervalFromScaled (49234535993531/97656250000000:ℚ) (3655368939238,3660865169045), powerIntervalFromScaled (537649655569104643/1000000000000000000:ℚ) (4017660686897,4023134008970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (35727189718768,35941408695528), powerIntervalFromScaled (29960916437/16446382080:ℚ) (35878348906726,36094189666611)⟩,⟨powerIntervalFromScaled (4318764445444867/3125000000000000:ℚ) (16075635059528,16087049385286), powerIntervalFromScaled (1428111891070004643/1000000000000000000:ℚ) (16868677557520,16881870392073)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (249/256:ℚ) (9423952251850,9426565362240), powerIntervalFromScaled (125/128:ℚ) (9505130695527,9507385249722)⟩ ![
    ⟨⟨powerIntervalFromScaled (351614683993/205579776000:ℚ) (31367108788127,31535909186891), powerIntervalFromScaled (11742144531/6852659200:ℚ) (31490681048514,31660730871028)⟩,⟨powerIntervalFromScaled (468441275793399891/500000000000000000:ℚ) (9086398806965,9087698555751), powerIntervalFromScaled (19513068312278547/20000000000000000:ℚ) (9644284537057,9644806053069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65614845637/41115955200:ℚ) (27062778257793,27189567311602), powerIntervalFromScaled (164361940061/102789888000:ℚ) (27177051952242,27304916529488)⟩,⟨powerIntervalFromScaled (253224749276699891/500000000000000000:ℚ) (3679770392982,3685266706960), powerIntervalFromScaled (10801439629198547/20000000000000000:ℚ) (4044288156234,4049757814571)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29960916437/16446382080:ℚ) (35878348906726,36094189666611), powerIntervalFromScaled (75050612461/41115955200:ℚ) (36029846710879,36247315919065)⟩,⟨powerIntervalFromScaled (694003281723349891/500000000000000000:ℚ) (16178178137588,16189819190213), powerIntervalFromScaled (28686238408352547/20000000000000000:ℚ) (16976241914667,16989680339985)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9505130695527,9507385249722), powerIntervalFromScaled (251/256:ℚ) (9586680158614,9588571270358)⟩ ![
    ⟨⟨powerIntervalFromScaled (11742144531/6852659200:ℚ) (31490681048514,31660730871028), powerIntervalFromScaled (352913987867/205579776000:ℚ) (31614511097799,31785815257340)⟩,⟨powerIntervalFromScaled (470042255632199349/500000000000000000:ℚ) (9132069258798,9133307176678), powerIntervalFromScaled (979007442330115737/1000000000000000000:ℚ) (9693043651484,9693494822420)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164361940061/102789888000:ℚ) (27177051952242,27304916529488), powerIntervalFromScaled (109791177353/68526592000:ℚ) (27291581128124,27420525918099)⟩,⟨powerIntervalFromScaled (254360800818599349/500000000000000000:ℚ) (3704055169261,3709551327158), powerIntervalFromScaled (542478508406015737/1000000000000000000:ℚ) (4070797536986,4076263287873)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (36029846710879,36247315919065), powerIntervalFromScaled (50132622553/27410636800:ℚ) (36181683218318,36400787548530)⟩,⟨powerIntervalFromScaled (697000538750449349/500000000000000000:ℚ) (16280801354807,16292670286584), powerIntervalFromScaled (1440504671449115737/1000000000000000000:ℚ) (17083897110219,17097582356361)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9586680158614,9588571270358), powerIntervalFromScaled (63/64:ℚ) (9668600848526,9670123614207)⟩ ![
    ⟨⟨powerIntervalFromScaled (352913987867/205579776000:ℚ) (31614511097799,31785815257340), powerIntervalFromScaled (88390909951/51394944000:ℚ) (31738598997736,31911162413600)⟩,⟨powerIntervalFromScaled (943270939929390817/1000000000000000000:ℚ) (9177590745821,9178766695604), powerIntervalFromScaled (491172953276628917/500000000000000000:ℚ) (9741654469805,9742035145627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (109791177353/68526592000:ℚ) (27291581128124,27420525918099), powerIntervalFromScaled (82505795999/51394944000:ℚ) (27406365851019,27536395549358)⟩,⟨powerIntervalFromScaled (510977942961890817/1000000000000000000:ℚ) (3728221926388,3733717692990), powerIntervalFromScaled (272434610064528917/500000000000000000:ℚ) (4097187428935,4102649034031)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50132622553/27410636800:ℚ) (36181683218318,36400787548530), powerIntervalFromScaled (37673627599/20557977600:ℚ) (36333858515989,36554604650484)⟩,⟨powerIntervalFromScaled (1399988151981290817/1000000000000000000:ℚ) (16383503250145,16395601206231), powerIntervalFromScaled (723345065120828917/500000000000000000:ℚ) (17191641639809,17205574929511)⟩⟩]))

private theorem secondRRRRRRLChecked : secondRRRRRRL.check smallRowParametersB3T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9668600848526,9670123614207), powerIntervalFromScaled (253/256:ℚ) (9750892971969,9752042470671)⟩ ![
    ⟨⟨powerIntervalFromScaled (88390909951/51394944000:ℚ) (31738598997736,31911162413600), powerIntervalFromScaled (118071097247/68526592000:ℚ) (31862944809981,32036772407475)⟩,⟨powerIntervalFromScaled (946441822398502001/1000000000000000000:ℚ) (9222961863342,9224075714757), powerIntervalFromScaled (492834395830035753/500000000000000000:ℚ) (9790115522577,9790425560527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (27406365851019,27536395549358), powerIntervalFromScaled (330672835933/205579776000:ℚ) (27521406186395,27652525495066)⟩,⟨powerIntervalFromScaled (513218507726802001/1000000000000000000:ℚ) (3752269335188,3757764480286), powerIntervalFromScaled (273622050209585753/500000000000000000:ℚ) (4123456444261,4128913670568)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (36333858515989,36554604650484), powerIntervalFromScaled (150991153133/82231910400:ℚ) (36486372690686,36708767320244)⟩,⟨powerIntervalFromScaled (1405967774223802001/1000000000000000000:ℚ) (16486282369412,16498610487849), powerIntervalFromScaled (726434141468485753/500000000000000000:ℚ) (17299474005913,17313656554592)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (253/256:ℚ) (9750892971969,9752042470671), powerIntervalFromScaled (127/128:ℚ) (9833556734942,9834328028497)⟩ ![
    ⟨⟨powerIntervalFromScaled (118071097247/68526592000:ℚ) (31862944809981,32036772407475), powerIntervalFromScaled (177431471839/102789888000:ℚ) (31987548596092,32162645306525)⟩,⟨powerIntervalFromScaled (949597143552521807/1000000000000000000:ℚ) (9268181215808,9269232845476), powerIntervalFromScaled (988976081096527839/1000000000000000000:ℚ) (9838425349520,9838664614091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (330672835933/205579776000:ℚ) (27521406186395,27652525495066), powerIntervalFromScaled (649651937/403097600:ℚ) (27636702199611,27768915826903)⟩,⟨powerIntervalFromScaled (515443281193921807/1000000000000000000:ℚ) (3776196078881,3781690377243), powerIntervalFromScaled (549603133134327839/1000000000000000000:ℚ) (4149603207421,4155055827254)⟩⟩,
    ⟨⟨powerIntervalFromScaled (150991153133/82231910400:ℚ) (36486372690686,36708767320244), powerIntervalFromScaled (296642737/161239040:ℚ) (36639225829055,36863275652963)⟩,⟨powerIntervalFromScaled (1411939931623021807/1000000000000000000:ℚ) (16589137265198,16601696676924), powerIntervalFromScaled (1459039115740327839/1000000000000000000:ℚ) (17407392717773,17421825733540)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9833556734942,9834328028497), powerIntervalFromScaled (255/256:ℚ) (9916592342750,9916980475789)⟩ ![
    ⟨⟨powerIntervalFromScaled (177431471839/102789888000:ℚ) (31987548596092,32162645306525), powerIntervalFromScaled (71102519123/41115955200:ℚ) (32112410417529,32288781178201)⟩,⟨powerIntervalFromScaled (952736888334950259/1000000000000000000:ℚ) (9313247416736,9314236708134), powerIntervalFromScaled (496133879188712801/500000000000000000:ℚ) (9886582499457,9886750862361)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/403097600:ℚ) (27636702199611,27768915826903), powerIntervalFromScaled (331972139807/205579776000:ℚ) (27752253955910,27885566616427)⟩,⟨powerIntervalFromScaled (517652248686850259/1000000000000000000:ℚ) (3800000852965,3805494084303), powerIntervalFromScaled (275973151100012801/500000000000000000:ℚ) (4175626355045,4181074146000)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (36639225829055,36863275652963), powerIntervalFromScaled (151584438607/82231910400:ℚ) (36792418017596,37018129743636)⟩,⟨powerIntervalFromScaled (1417904611631250259/1000000000000000000:ℚ) (16692066496805,16704858325661), powerIntervalFromScaled (732601307460462801/500000000000000000:ℚ) (17515396291350,17530080975022)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (255/256:ℚ) (9916592342750,9916980475789), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (71102519123/41115955200:ℚ) (32112410417529,32288781178201), powerIntervalFromScaled (927505853/535364000:ℚ) (32237530335653,32415180089852)⟩,⟨powerIntervalFromScaled (477930520876337231/500000000000000000:ℚ) (9358159088663,9359085932095), powerIntervalFromScaled (3982175228342501/4000000000000000:ℚ) (9934585530253,9934682870390)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331972139807/205579776000:ℚ) (27752253955910,27885566616427), powerIntervalFromScaled (649651937/401523000:ℚ) (27868061520427,28002477935076)⟩,⟨powerIntervalFromScaled (259922697795387231/500000000000000000:ℚ) (3823682365101,3829174314043), powerIntervalFromScaled (2217094366432101/4000000000000000:ℚ) (4201524535815,4206967280738)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151584438607/82231910400:ℚ) (36792418017596,37018129743636), powerIntervalFromScaled (296642737/160609200:ℚ) (36945949342658,37173329687097)⟩,⟨powerIntervalFromScaled (711930900879687231/500000000000000000:ℚ) (16795068630199,16808093992945), powerIntervalFromScaled (5885435067240501/4000000000000000:ℚ) (17623483249242,17638420794346)⟩⟩]))

private theorem secondRRRRRRRChecked : secondRRRRRRR.check smallRowParametersB3T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split secondRRRRRRL secondRRRRRRR

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB3T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRRLChecked secondRRRRRRRChecked

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB3T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB3T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB3T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB3T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB3T4Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB3T4Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB3T4Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB3T4Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB3T4Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB3T4Pack4Fast.wy smallRowParametersB3T4Pack4Fast.wz smallRowParametersB3T4Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((313/100:ℚ)):ℝ)≤p → p≤(((157/50:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(927505853/1070728000:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(3150337181/3212184000:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((5311606273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4354406273129/8000000000000:ℚ)):ℝ)*|v|^p+(((96753/500000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((313/100:ℚ)):ℝ)≤p → p≤(((157/50:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(649651937/803046000:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6209415273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3328911273129/8000000000000:ℚ)):ℝ)*|v|^p+(((20459/100000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((313/100:ℚ)):ℝ)≤p → p≤(((157/50:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((5618447273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5178191273129/8000000000000:ℚ)):ℝ)*|v|^p+(((63017/1000000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB3T2Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB3T3Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2.smallRow310TriangleB3T4Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
